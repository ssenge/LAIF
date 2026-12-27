# The sharp exponent for coefficientwise powers of real-rooted quintics

*27 December 2026*

**Setting.** For a polynomial f = Σ a_j X^j with all a_j > 0 let T_p f = Σ a_j^p X^j. Let C_n be the set of such f of exact degree n with only real (hence negative) zeros; repeated zeros are allowed. For which exponents p does T_p map C_n to real-rooted polynomials? In [1] it was shown that every p ≥ 7/5 works for n = 5, with five distinct zeros, and the optimal bound was left open. The question for general degree is asked in [2, Question 38.4]; a sharp quartic exponent is given in [3], powers of binomial rows are treated in [4], and in [5] it was shown that all sufficiently large p work in each fixed degree.

Let g4(p) = 6^p + 2 - 2·4^p and let p4 = 1.1477203... be its unique zero above 1 (Lemma 1). "Good at p" means: T_p f has n distinct real zeros.

## Results

**Theorem 1 (degree 5).** For real p, T_p maps every f in C_5 to a real-rooted polynomial if and only if p = 1 or p ≥ p4. For p ≥ p4 the five zeros of T_p f are distinct.

**Theorem 2 (degree 4).** The same set of exponents holds for C_4. For p > p4 the zeros are distinct; at p = p4 they can coincide, and they do for (1+X)^4.

**Theorem 3 (degrees 2 and 3).** T_p preserves real-rootedness on C_2 and on C_3 if and only if p ≥ 1, with distinct zeros for p > 1.

| Class | before | here |
|---|---|---|
| quintics, sufficient | p ≥ 7/5 [1] | p ≥ p4 = 1.14772... |
| quintics, necessary | p = 8/7 = 1.142... fails [1] | p = 1 or p ≥ p4 |
| quartics | sharp exponent p4 stated in [3] | a further proof |

The extremal quintics are (1+X)^4 (1+εX) with ε → 0, so the quintic threshold is the quartic one. One step of the proof of Theorem 1 (Lemma 6) is a computer check with outward-rounded interval arithmetic.

The proof is self-contained up to: Newton's inequalities, Hurwitz's theorem, the intermediate value theorem,
and the computer check in Lemma 6 (`sim/boxes.cpp`; constants in `sim/constants.py`).

## 0. Notation and elementary facts

N_j = a_{j-1} a_{j+1} / a_j^2 (1 ≤ j ≤ n-1). Newton: N_j ≤ j(n-j)/((j+1)(n-j+1)). So always N_j ≤ 1/2 for n ≤ 5;
N_1, N_4 ≤ 2/5 for n = 5; N_1, N_3 ≤ 3/8 for n = 4. Also T_p(f(cX)) = (T_p f)(c^p X), T_p commutes with
f → X^n f(1/X), and T_p(cf) = c^p T_p f. Throughout q = p - 1.

**Lemma 1 (binomial rows).**
(a) T_p (1+X)^2 has two distinct real zeros for p > 1, and T_p (1+X)^3 has three for p > 1.
(b) g4 has exactly one zero p4 > 1, g4 < 0 on (1,p4), g4 > 0 on (p4,oo), and 1.1477203 < p4 < 1.1477204.
    (1+X)^4 is good at p for p > p4, and T_p(1+X)^4 has a non-real zero for 1 < p < p4.
(c) (1+X)^5 is good at p for p ≥ 1.14.

Proof. For a reciprocal polynomial put Y = -(X + 1/X); a pair of distinct negative zeros X, 1/X corresponds to Y > 2.
(a) 4^p > 4. The cubic is (1+X)(1+(3^p-1)X+X^2) and 3^p-1 > 2.
(b) g4(p)/4^p = (3/2)^p + 2·4^{-p} - 2 is strictly convex, vanishes at p = 1 and has negative slope there; this gives
the sign pattern. T_p(1+X)^4 = X^2 h(Y), h(Y) = Y^2 - 4^p Y + 6^p - 2, h(2) = g4(p), vertex 4^p/2 > 2 for p > 1.
Discriminant: (16^p - 4·6^p + 8)/6^p = (8/3)^p + 8·6^{-p} - 4 is convex, 0 at p = 1 with positive slope there, so
positive for p > 1. If p > p4, both zeros of h are distinct and > 2. If 1 < p < p4, then h(2) < 0 < h(0), so h has a
zero in (0,2), which gives non-real X.
(c) T_p(1+X)^5 = (1+X) X^2 h(Y), h(Y) = Y^2 - (5^p-1)Y + 10^p - 5^p - 1, vertex > 2.
h(2) = 10^p - 3·5^p + 5 = 5^p (2^p + 5^{1-p} - 3); the bracket is strictly convex, 0 at p = 1 and positive at 1.14,
so it is positive for p ≥ 1.14. Discriminant = 25^p + 2·5^p + 5 - 4·10^p = 10^p((5/2)^p + 2·2^{-p} + 5·10^{-p} - 4), and
the bracket is convex, 0 at p = 1 with positive slope. So h has two distinct zeros > 2, and X = -1 is a fifth zero. ∎

**Lemma 2 (large p).** If n ≤ 5 and p > 2, every f in C_n is good at p.
Proof. N_j^p < 1/4. Put s_j = (a_{j-1}/a_{j+1})^{1/2}, x_j = s_j^p, 1 ≤ j ≤ n-1; the s_j increase strictly since the
a_{i-1}/a_i do. At X = -x_j the terms of T_p f, divided by the j-th term, are 1 at index j, -u at j-1 and at j+1 with
u = N_j^{p/2} < 1/2, and on each side the further terms alternate, starting with +, with decreasing absolute value (log-concavity
and u < 1). So the sum is ≥ 1 - 2u > 0 and T_p f(-x_j) has sign (-1)^j. With the signs at 0 and at -oo there are n sign
changes. ∎

**Lemma 3 (clusters).** Let p_m → P > 0 and f_m in C_n, and let the zeros split into groups such that zero ratios
inside a group stay bounded and ratios between consecutive groups tend to infinity. Suppose the groups have sizes d_i,
and every member of C_{d_i} is good at P. Then, for a subsequence, f_m is good at p_m for all large m.
Proof. Let c_i = c_i(m) be the modulus of a zero in group i. After passing to a subsequence and dividing by a suitable constant,
f_m(c_i X) → X^{e_i} F_i(X) coefficientwise, F_i in C_{d_i}, e_i the number of zeros in smaller groups. As t → t^p is
jointly continuous on [0,oo) x (0,oo), T_{p_m}(f_m(c_i X)) → X^{e_i} T_P F_i. T_P F_i has d_i distinct negative zeros.
By Hurwitz, T_{p_m}(f_m(c_i X)) has one zero near each, and that zero is real because the coefficients are real. In
the original variable these zeros have size c_i^{p_m} up to bounded factors, and the ratios of these scales tend to infinity, so zeros
from different groups are distinct. Total: sum d_i = n. ∎

## 1. The critical equation

**Lemma 4.** Let p > 0, and let f in C_n be such that T_p F is real-rooted for all F in C_n near f, but T_p f has a multiple
zero -s. Let -r_1, ..., -r_k be the distinct zeros of f with multiplicities m_1, ..., m_k. Then

&emsp;b_j := a_j^{p-1} s^j = sum_l P_l(j) r_l^j  (0 ≤ j ≤ n),  P_l a polynomial of degree ≤ m_l - 2 (P_l = 0 if m_l = 1).  

Proof. Put W = prod (X+r_l)^{m_l - 1}. Moving a whole zero -r_l without splitting it, and changing the leading coefficient, gives smooth
two-sided curves f_t in C_n with f_0 = f; their derivatives h at t = 0 span {f, f/(X+r_l)} = W · {polynomials of degree ≤ k}
(Lagrange interpolation). Any single h in this span is the derivative of such a curve. Set G_t = T_p f_t and
L(h) = sum (-1)^j b_j h_j, so d/dt G_t(-s) = p L(h) at t = 0.
Claim: L(h) = 0. Suppose L(h) ≠ 0. Let M ≥ 2 be the order of the zero -s of G_0 and A = G_0^{(M)}(-s)/M!. Then, locally uniformly in w,  
&emsp;G_t(-s + |t|^{1/M} w)/|t| → A w^M + sign(t) p L(h)   as t → 0+ or t → 0-.  
For M = 2 one of the two signs gives a limit with non-real zeros, for M ≥ 3 both do. By Hurwitz G_t then has non-real zeros for
small t of that sign, a contradiction.
So the functional L on polynomials of degree ≤ n vanishes on all multiples of W. The space of such functionals has dimension deg W = n-k
and is spanned by h → ((X d/dX)^i h)(-r_l), 0 ≤ i ≤ m_l - 2. Comparing coefficients gives the formula. ∎

**Lemma 5 (few terms).** In Lemma 4 let p > 1 and q = p - 1. Then
(i) k = n and k = n-1 are impossible;
(ii) if n ≥ 3 and k = n-2, then N_{n-1}^q > 1 - 1/(n-1)^2 or N_1^q > 1 - 1/(n-1)^2.
Proof. Note b_{j-1} b_{j+1} / b_j^2 = N_j^q, which is < 1. (i) k = n gives b = 0, but b_j > 0. k = n-1 gives b_j = α r^j, so N_j^q = 1.
(ii) Either b_j = α r^j + β r'^j with r > r', or b_j = (α + β j) r^j. By (i) α, β ≠ 0 in the first case and β ≠ 0 in the second.
First case: b_j^2 - b_{j-1}b_{j+1} = -α β (r r')^{j-1}(r-r')^2 > 0, so α β < 0.
If α > 0 > β, let λ = r/r' > 1, κ = α/|β|; b_0 > 0 gives κ > 1, and  
&emsp;1 - N_j^q = κ λ^{j-1}(λ-1)^2/(κ λ^j - 1)^2 < λ^{j-1}(λ-1)^2/(λ^j-1)^2  
            = λ^{j-1}/(1+λ+...+λ^{j-1})^2 ≤ 1/j^2
(the middle term decreases in κ; the last step is AM-GM). Take j = n-1. If α < 0 < β, reverse the order of the
coefficients (b_n > 0 replaces b_0 > 0) and get the statement for N_1.
Second case: 1 - N_j^q = β^2/(α+β j)^2; if β > 0 then α = b_0 > 0 and this is < 1/j^2. If β < 0, reverse. ∎

## 2. Degrees 2, 3, 4

**Proposition A.** Every f in C_1, C_2, C_3 is good at every p > 1. Every f in C_4 is good at every p > p4.

Proof. C_1 is trivial. Induct on n = 2, 3, 4, with p₀ = 1 for n ≤ 3 and p₀ = p4 for n = 4. Suppose some f is not good at some p_1 > p₀.
Let P be the supremum of all p at which some member of C_n is not good. By Lemma 2, p₀ < p_1 ≤ P ≤ 2. Take f_m not good at p_m → P.
If some ratios of zeros of f_m are unbounded, then on a subsequence there are at least two groups as in Lemma 3, of sizes < n, whose classes are good at P by
induction (P > p₀, and p4 > 1); Lemma 3 contradicts the choice of f_m. So after scaling f_m → f in C_n on a subsequence. Being good is an open condition in
(f,p), so f is not good at P. For p > P all of C_n is good at p; letting p → P, T_P F is real-rooted for every F in C_n (Hurwitz).
So T_P f is real-rooted with a multiple zero and Lemma 4 applies, with q = P - 1 > p₀ - 1.
- k = n and k = n-1: impossible by Lemma 5(i). For n = 2 nothing is left, for n = 3 only k = 1.
- n = 4, k = 2: q > 0.1477 and N_1, N_3 ≤ 3/8, so N^q ≤ (3/8)^0.1477 < 8/9. This contradicts Lemma 5(ii).
- k = 1: f is c(1+rX)^n and is good at P by Lemma 1. Contradiction. ∎

With Lemma 1(b) and the failure for p < 1 shown in Section 4, this proves Theorems 2 and 3 (at p = p4 take limits p → p4+).

## 3. Degree 5

**Lemma 6 (two one-parameter families; computer-assisted).** Let q in [0.1477, 1]. For  
&emsp;A: f = (1+X)^4(1+tX), 0 < t < 1, multiplicities (4,1);   B: f = (1+X)^3(1+tX)^2, 0 < t < 1, multiplicities (3,2),  
no s > 0 satisfies the conclusion of Lemma 4.

Proof. The conclusion says b_j = Q(j), deg Q ≤ 2 (A), or b_j = α + β j + γ t^{-j} (B). With the shift E these sequences are killed by
(E-1)^3, respectively by (E-1)^2(tE-1). So, for j = 0,1,2,  
&emsp;k3 b_{j+3} - k2 b_{j+2} + k1 b_{j+1} - k0 b_j = 0,   (k0,k1,k2,k3) = (1,3,3,1) for A and (1, 2+t, 1+2t, t) for B.  
Let R_j = N_j^q and z = b_3/b_2 > 0. Dividing by b_2 and using b_{j+1}/b_j = R_j b_j/b_{j-1}, the values b_0,...,b_5 become
R1 R2^2/z^2, R2/z, 1, z, R3 z^2, R4 R3^2 z^3, and the three equations become  
&emsp;E0: k3 z^3        - k2 z^2    + k1 R2 z - k0 R1 R2^2 = 0,  
&emsp;E1: k3 R3 z^3     - k2 z^2    + k1 z    - k0 R2      = 0,  
&emsp;E2: k3 R4 R3^2 z^3 - k2 R3 z^2 + k1 z   - k0         = 0.  
Here R_j is an explicit function of (t,q): the coefficients are polynomials in t with nonnegative coefficients. s is eliminated.
The program `sim/boxes.cpp` shows by bisection that on every box of a cover of [0,1] x [0.1477,1] x {z} at least one of E0, E1, E2 has a fixed strict sign.
It uses z in [0,4] and w = 1/z in [0,1/4] (equations multiplied by w^3). N_j is enclosed by monotonicity of numerator and denominator in t,
and by N_j ≤ 1/2.
In B, N_4 = (1+6t+3t^2)/(2+3t)^2 after cancelling t^2, so the enclosure extends to t = 0.
Covered: A completely; B with z ≤ 4 completely; B with z ≥ 4 for t ≥ 0.001.
Left: B, 0 < t ≤ 0.001, z ≥ 4. Subtracting E1 from R3·E0 and dividing by z:  
&emsp;(1-R3)(1+2t) z = (2+t)(1-R2R3) - R2(1-R1R2R3)/z < 2+t.  
There N_3 ≤ (3+6t+t^2) t(2+3t) ≤ 0.00603, R3 ≤ N_3^0.1477 < 0.471, so z < (2+t)/(1-R3) < 4 (`sim/constants.py`). Contradiction. ∎

**Proposition B.** Every f in C_5 is good at every p ≥ p4.

Proof. First p > p4. As in Proposition A: if this fails, let P in (p4,2] be the supremum of bad exponents. Sequences of bad f_m with
unbounded zero ratios are excluded by Lemma 3 and Proposition A (all groups have size ≤ 4 and P > p4). So there is f in C_5 to which Lemma 4 applies at P, and
q = P-1 in (0.1477, 1].
- k = 5, 4: impossible by Lemma 5(i).
- k = 3: N_1, N_4 ≤ 2/5 and (2/5)^0.1477 < 15/16, against Lemma 5(ii).
- k = 2: multiplicities {4,1} or {3,2}. After scaling, f is a multiple of (1+X)^4(1+tX) or (1+X)^3(1+tX)^2, t ≠ 1; X^5 f(1/X) is of the same form with  
&emsp;1/t for t, and it satisfies the same hypotheses. So 0 < t < 1 and Lemma 6 gives a contradiction.  
- k = 1: good by Lemma 1(c).
Now p = p4. T_{p4}F is real-rooted for all F in C_5 (limit p → p4+). If T_{p4}f had a multiple zero, Lemma 4 would apply with q = p4 - 1 > 0.1477,
and the same four cases give a contradiction. ∎

## 4. Failure for all other exponents

1 < p < p4: T_p(1+X)^4 has a non-real zero (Lemma 1). T_p((1+X)^4(1+eX)) → T_p(1+X)^4 as e → 0+, so by Hurwitz a non-real zero persists for small e.
0 < p < 1: 4^p < 4, so T_p (1+X)^2 has non-real zeros, and so has T_p of (1+X)^2(1+eX)^{n-2} for small e.
p = 0: 1+X+...+X^n has a non-real zero for n ≥ 2. p < 0: N_j^p > 1 contradicts Newton's inequality for a real-rooted polynomial.
This proves the theorems. ∎

## 5. Files and scope

- `sim/boxes.cpp`: the bisection of Lemma 6. Every floating-point operation is widened outward by one unit in the last place, and logarithm and exponential are series with explicit tail bounds. The four runs `boxes A z`, `boxes A w`, `boxes B z`, `boxes B w` exclude 3,141,193, 1, 2,406,769 and 12,079 boxes.
- `sim/constants.py`: interval arithmetic for every constant used above.

The computer check assumes IEEE double arithmetic with rounding to nearest. The proofs are not formalized. Degrees 6 and higher are not covered.

## References

1. M. Kim. Real zeros of coefficientwise powers of quintics. Hexagon preprint 2612.01448v1, 2026.
2. A. Khare. Matrix Analysis and Entrywise Positivity Preservers. Lecture notes, Question 38.4.
3. The sharp exponent for ordinary Hadamard powers of quartics with positive coefficients. Preprint, 2026. doi:10.5281/zenodo.22346503.
4. Z. Kabluchko and A. Marynych. Real-rootedness of Σ_k binom(n,k)^γ z^k and Σ_k z^k/(k!)^γ. arXiv:2611.40129, 2026.
5. Y. Wang and B. Zhang. Hadamard powers of polynomials with only real zeros. Linear Algebra and its Applications 439 (2013), 3173-3176.
