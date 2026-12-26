# Discrete-time epidemic models: when R₀ > 1 gives a globally stable endemic level, and when it does not

*26 December 2026*

**Question.** In the discrete-time SIR model with births and deaths

S' = 1-m + m S e^(-bI), I' = m S (1-e^(-bI)) + m k I, with 0 < m < 1, 0 ≤ k ≤ 1, b > 0,

a susceptible individual escapes infection during one step with probability e^(-bI). In [1] it was conjectured that R₀ = bm/(1-mk) > 1 always implies global stability of the endemic equilibrium. This was proved there on an open set of parameters that contains the case of no recovery (k = 1).

## 1. Results

**The conjecture holds**, and so does a much more general statement. For R₀ > 1 the function

V = S - S\* ln S + I - I\* ln I

decreases along every orbit with S, I > 0 outside the endemic equilibrium (S\*, I\*).

**Theorem 1 (threshold theorem).** Take any number of groups with an irreducible contact structure, any finite network of infected stages, any number of susceptible subclasses per group, births and deaths, and escape probabilities of mixed-Poisson form G(x) = E exp(-Θ·x) with a random vector Θ ≥ 0 of finite mean. The exact model is in Section 2. If R₀ ≤ 1, the infection dies out from every start. If R₀ > 1, there is exactly one endemic equilibrium, and it is stable and attracts every orbit that starts with all classes positive.

The theorem contains the SIR and SEIR maps, every finitely supported or phase-type generation interval, disease-induced death with mass-action force, negative binomial escape (individual differences in exposure), and vaccines that are leaky or wane. It does not cover loss of immunity after infection.

**Theorem 2 (the exact condition for this method).** For a general escape function 1-F(bI) in the SIR map, V does not increase for any parameters if and only if a relative-entropy inequality (K) between F and the logarithm holds. (K) implies global stability of the endemic equilibrium.

**Theorem 3 (a sharp local law).** One group with an arbitrary generation interval: let E be the escape probability at the endemic equilibrium, m the survival probability per step and a the elasticity of the infection probability with respect to the force of infection. If |a| < (1+mE)/(1+m), the equilibrium is locally stable for every generation interval. If |a| is larger, some generation interval makes it unstable.

**Corollary (Poisson escape is the borderline).** Write F(z) = z - cz² + o(z²). Mixed-Poisson escape has c ≥ 1/2, with equality only for Poisson. For every F with c < 1/2 (and the regularity in Section 6) there is an SEIR map with R₀ > 1 and an unstable endemic equilibrium. The converse does not hold: c > 1/2 alone does not give stability.

**Examples without stability.**
- SEIR with F = min(bI, 1), survival 9/10 and b = 10 has R₀ = 8.1 and an unstable endemic equilibrium (exact rational computation).
- SIRS with Poisson escape, immunity of exactly two steps and no mortality: the endemic equilibrium is unstable for every R₀ > 3 + e/(e-1) ≈ 4.582.

**Theorem 4 (slow loss of immunity).** If immunity is lost at a constant rate below an explicit positive bound, the endemic equilibrium of the SIRS map with Poisson escape is still globally stable for R₀ > 1. It is locally stable for every rate.

Threshold theorems with Lyapunov functions of this type are known for continuous time, for example for age-of-infection models [2]. The discrete-time framework with a general generation interval is described in [3].

## 2. The model

```text
Groups i = 1..n. Group i has susceptible subclasses k in K_i (vaccinated, waned, risk behaviour, ...); i(k) is
the group of k. There are d infected states x = (x_1..x_d), any stages in any groups.

    S_k' = Lam_k + sum_{l in K_i(k)} P_kl S_l G_l(x)
    x_j' = sum_l A_jl x_l + sum_k b_{j,i(k)} p_k S_k F_k(x),      F_k = 1 - G_k,   p_k = sum_l P_lk.       (1)

Assumptions.
- (A1) Lam, P, A, b >= 0; 0 <= p_k < 1 (column sums of P; mortality); spectral radius rho(A) < 1; no column of b is 0.
- (A2) Mixed-Poisson escape: G_k(x) = E exp(-Theta_k . x), Theta_k a random vector in [0,inf)^d with finite mean Tb_k.
  (Theta_k constant: Poisson. Gamma: negative binomial. Theta_k = 0 allowed: perfectly protected subclass.)
- (A3) S^0 = (I - P)^{-1} Lam > 0 (every subclass is supplied).
- (A4) M0 = A + B diag(S^0) Tb is irreducible, where B_jk = b_{j,i(k)} p_k and Tb has rows Tb_k.
For d = 1 irreducible means M0 > 0. Infected states that can never be reached, or never lead to further infection, are
removed first. In particular the last age class of a generation-interval distribution must have positive infectivity, and a
phase-type distribution is taken in reduced form.
R0 := rho((I-A)^{-1} B diag(S^0) Tb). By the standard M-matrix argument R0 - 1 and rho(M0) - 1 have the same sign.
```

*What is covered.* SEIR with any number of stages and infectivity depending on the stage; disease-induced death, which only lowers A, with mass-action force; incidence I/N with constant group sizes. A breakthrough infection has the same course and infectivity as any other infection in the group, since b depends only on i(k). So vaccines that lower infectivity or shorten infection after breakthrough are not covered, and neither are susceptibles that move between groups with different b, or I/N with disease-induced death.

Notation: g(u) = u-1-ln u ≥ 0, zero only at u = 1; h(u) = (1-e^(-u))/u. "WAM" is the weighted inequality of the arithmetic and geometric mean: -ln(Σ w_a z_a) ≤ -Σ w_a ln z_a for weights w_a ≥ 0 with sum 1.

In the statement of Theorem 1 (R₀ > 1) all starts with S(0) > 0, x(0) > 0 are attracted. If M0 is primitive, x(0) ≠ 0 is enough.

## 3. The key inequality

```text
Lemma 1. Fix x* > 0, E = G(x*), F* = 1 - E, for one k. Put
om_j = x*_j kap_j, kap_j = E[Theta_j h(Theta.x*)] = H_j(x*), H_j(x) = E[Theta_j h(Theta.x)]. Then sum_j om_j = F*, and
for x > 0

    KL(x) := -E ln(G(x)/E) - F* ln(F(x)/F*) <= sum_j om_j g(x_j/x*_j).                                  (2)

(KL is the relative entropy of the escape probability at x* with respect to that at x.) If equality holds, then
F(x) = F* and x_j = x*_j for all j with om_j > 0. (For Theta = 0 read both sides as 0.)

Proof. 1 - e^{-u} = u h(u), so F(x) = sum_j x_j H_j(x), and sum om_j = F*. With y_j = x_j/x*_j,
F/F* = sum_j (om_j/F*) y_j H_j(x)/H_j(x*), so by WAM
    -F* ln(F/F*) <= -sum_j om_j [ln y_j + ln(H_j(x)/H_j(x*))].
G and H_j(x) = E int_0^1 Theta_j e^{-t Theta.x} dt are mixtures of exponentials, hence log-convex (Hoelder). So
-ln G and -ln H_j lie below their tangents at x*. Therefore
    D(x) := KL(x) - sum om_j g(y_j) <= L.(x - x*)
for a constant vector L, with equality at x*. Both sides are differentiable at the interior point x*, so L = grad D(x*).
But grad D(x*) = 0, because relative entropy has a critical point at equality and g'(1) = 0. So L = 0 and D <= 0.
Equality: ln H_j must be affine on the segment from x* to x. This forces t Theta.(x - x*) to be a.s. constant under the
measure Theta_j dt dP, so Theta.(x - x*) = 0 a.s. on {Theta_j > 0}, for each j with om_j > 0. Hence G(x) = E and
H_j(x) = H_j(x*). Equality in WAM makes all y_j (om_j > 0) equal, and their value is F/F* = 1. QED
```

## 4. Proof of Theorem 1

```text
Bounds. S(t+1) <= P S(t) + Lam, so S(t) is bounded and limsup S <= S^0. Then x is bounded since rho(A) < 1. By (A3)
no row of (Lam, P) is zero, so S > 0 is preserved, and S(t) > 0 for t >= K for any S(0) >= 0.
M0 has no zero row or column, so S > 0, x > 0 is preserved, and S > 0, x != 0 implies x' != 0. The support of x' equals
that of M0 x when S > 0; hence primitivity gives x(t) > 0 for large t if S(0) > 0 and x(0) != 0.

Existence for R0 > 1. For x >= 0 let S(x) = (I - P diag G(x))^{-1} Lam. Then 0 < S(x) <= S^0 and S(x) -> S^0 as x -> 0.
Let T(x) = A x + B diag(S(x)) F(x). Equilibria are the fixed points of T. With X = (I-A)^{-1} B S^0, T maps
{0 <= x <= X} into itself. Since F_k(x) >= sum_j x_j E[Theta_kj e^{-|Theta_k||x|}], and this expectation tends to Tb_kj
by monotone convergence, for each eps there is r > 0 with T(x) >= (1-eps) M0 x for |x| <= r. Let l > 0 be the left Perron
vector of M0 and choose (1-eps) rho(M0) >= 1. T(x) has the support of M0 x, so T(x) != 0 for x != 0, and l.T has a
positive minimum d0 on {0 <= x <= X, |x| >= r}. For small 0 < delta <= d0 the set {0 <= x <= X, l.x >= delta} is nonempty
(X != 0), compact, convex and invariant under T. Brouwer gives a fixed point x* != 0; its support is invariant under
the irreducible pattern of M0, so x* > 0.

Endemic Lyapunov function. Let om_kj, kap_kj, E_k, F*_k be as in Lemma 1 for the class k, and
M = A + B diag(S*) kap. The equilibrium equation is M x* = x*. M has the zero pattern of M0, so it is irreducible, and
its positive eigenvector x* shows rho(M) = 1. Let d > 0 be the left Perron vector, d^T M = d^T. Put
    c_k = (d^T b)_{i(k)} > 0,   V = sum_k c_k S*_k g(S_k/S*_k) + sum_j d_j x*_j g(x_j/x*_j).
c is constant on each group, and this gives the matching identity
    sum_l c_l P_lk = c_k p_k = sum_j d_j B_jk.                                                            (3)
Let s_k = S_k/S*_k, y_j = x_j/x*_j, Q_k = c_k p_k S*_k. Then

    V' - V <= - sum_k c_k (1-p_k) S*_k g(s_k) + sum_k Q_k [ KL_k(x) - sum_j om_kj g(y_j) ] <= 0.           (4)

Proof of (4). Write s_k' = w_k + sum_l pi_kl s_l G_l/E_l, w_k = Lam_k/S*_k, pi_kl = P_kl S*_l E_l/S*_k; the weights sum
to 1. WAM on s_k'/s_k gives -ln(s_k'/s_k) <= w_k ln s_k - sum_l pi_kl [ln(s_l G_l/E_l) - ln s_k]. Multiply by c_k S*_k and
sum; by (3), sum_k c_k S*_k pi_kl = Q_l E_l. The S part of V' - V is at most
    sum_k { c_k S*_k w_k + Q_k [ s_k G_k - E_k ln(s_k G_k/E_k) ] - c_k S*_k (s_k - ln s_k) }.
Write y_j' = sum_l a_jl y_l + sum_k al_jk s_k F_k/F*_k, a_jl = A_jl x*_l/x*_j, al_jk = B_jk S*_k F*_k/x*_j; weights sum
to 1 (classes with F_k = 0 do not appear). WAM on y_j'/y_j, multiplied by d_j x*_j and summed, using (3) in the form
sum_j d_j x*_j al_jk = Q_k F*_k: the x part is at most
    sum_k Q_k [ s_k F_k - F*_k ln(s_k F_k/F*_k) ] + sum_j d_j x*_j { sum_l a_jl (y_l - ln y_l) - (y_j - ln y_j) }.
Add them. G_k + F_k = 1 removes all products s_k F_k. The terms in s_k are Q_k (s_k - ln s_k) - c_k S*_k (s_k - ln s_k),
which is -c_k(1-p_k) S*_k (g(s_k) + 1). The terms in G, F are Q_k KL_k. For the last sum use u - ln u = g(u) + 1 and
sum_l a_jl = 1 - sum_k al_jk: it equals
    sum_j [ sum_l d_l A_lj - d_j ] x*_j g(y_j) - sum_k Q_k F*_k,
and d^T(I - A) = d^T B diag(S*) kap = (sum_k Q_k kap_kj)_j turns the first part into -sum_k Q_k sum_j om_kj g(y_j).
Constants: sum_k [ c_k S*_k w_k - c_k(1-p_k) S*_k - Q_k F*_k ] = 0, because sum_k c_k S*_k w_k =
sum_k (c_k S*_k - Q_k E_k). This proves the first inequality; Lemma 1 is the second. QED

Conclusion of (b). V is continuous on the open orthant, V -> infinity at its boundary and at infinity, and V = 0 only
at the equilibrium. So V' <= V gives stability, precompactness in the interior, and LaSalle: the omega-limit set is a
compact invariant set of full orbits on which V' = V. There (4) gives s = 1 (as p_k < 1), and Lemma 1 gives
F_k(x) = F*_k for all k with Q_k > 0. So x' = A x + B(S*F*) along a bounded two-sided orbit; with rho(A) < 1 this gives
x = x*. Uniqueness follows, since any equilibrium with x != 0 is positive and is attracted to x*.
Nothing here used primitivity: V only needs x > 0. Without it boundary cycles exist (SEIR with one latent and one infectious
step, started with X > 0 = I: latent and infectious individuals alternate, so new infections occur only at every second step. The
cycle solves z/F(z) = R0(1-m^2)/(1-m^2(1-F(z))); the left side increases from 1 and the right side decreases from R0, so for R0 > 1
there is exactly one), but they attract no interior orbit.

Proof of (a). Let l > 0, l^T M0 = rho l^T, rho = rho(M0) <= 1, c_k = (l^T b)_{i(k)}, V0 = sum c_k S^0_k g(S_k/S^0_k) + l.x.
The same computation with G* = 1, F* = 0 gives, with Q_k = c_k p_k S^0_k,
    V0' - V0 <= -sum c_k (1-p_k) S^0_k g(s_k) + sum_k Q_k (-s_k F_k - ln G_k) + sum_k Q_k s_k F_k + l^T(A - I) x.
Jensen gives -ln G_k(x) <= Tb_k.x, and sum_k Q_k Tb_k = l^T B diag(S^0) Tb, so
    V0' - V0 <= -sum c_k (1-p_k) S^0_k g(s_k) - (1-rho) l.x <= 0.
V0 is positive definite at (S^0,0), so that point is stable. On the limit set S = S^0 for all time, so P(S^0 F) = 0,
so F_k = 0 whenever p_k > 0: no new infections, x' = A x, and x = 0 on bounded two-sided orbits. This includes R0 = 1. QED
```

*The SIR map.* Here n = d = 1, P = m, A = mk, b = 1 and Θ is the constant b of Section 1. The function V is the one given there, up to a constant. If k = 0 and S(0) = 0, the infection dies out, so this limiting case needs S(0) > 0.

## 5. Theorem 2

```text
Take S' = 1-m+mSG(bI), I' = mSF(bI)+mkI, F(0) = 0, 0 < F < 1, F continuous. The derivation of (4) uses no property of F, and gives
V' - V <= -(1-m)S* g(s) + mS* Phi(z; z*), z = bI, z* = bI*, with

    Phi(z; z*) = KL(F(z*) || F(z)) - F(z*) g(z/z*),
    KL(p||q) = p ln(p/q) + (1-p) ln((1-p)/(1-q)).
    (K)   Phi(z; z*) <= 0 for all z, z* > 0, with equality only for z = z*.

Theorem 2. (i) Under (K) the endemic equilibrium of the SIR map is globally stable whenever it exists. More
generally Theorem 1(b) holds with G_k(x) = 1 - F_k(theta_k.x) for fixed vectors theta_k >= 0 and any F_k with (K),
for the equilibria that exist.
(ii) If Phi(z; z*) > 0 for one pair, then there are m, b (with k = 0, hence also with small k > 0) for which V increases
at some state. So (K) with <= is necessary for "V does not increase, for all m, k, b".
(iii) If F is C^2, (K) implies a(z)^2 <= 1 - F(z) for all z, where a(z) = z F'(z)/F(z). This is necessary, not sufficient.
Proof. (i) sum_j om_j g(y_j) with om_j = F* theta_j x*_j/(theta.x*) dominates F* g(theta.x/theta.x*) by convexity of g; the
rest is Section 4 (kap_kj = F*_k theta_kj/(theta_k.x*)).
For the SIR map (K) with <= is enough. On the limit set s = 1 at all times, so S* = 1-m+mS*G gives G = E and F = F*. Then
I' = mS*F* + mkI on a bounded two-sided orbit gives I = I*. With (ii): (K) with <= holds if and only if V is non-increasing for all
m, k, b, and it implies global stability.
(ii) Let k = 0, E = 1-F(z*), S* = (1-m)/(1-mE), I* = m S* F*, b = z*/I*: an endemic equilibrium at z*. At s = S/S* = E/G(z),
I/I* = z/z* =: y, let m -> 1. Then (1-m)/S* -> F*, s' -> F* + sG = F* + E = 1, y' = sF/F*, I*/S* -> F*, and
    (V'-V)/S* -> 1 - s + ln s + F*(y' - ln y' - y + ln y).
Here F* y' = sF = s - E, so the non-logarithmic part is 1 - s + s - E - F* y = F*(1 - y). The logarithms are
ln s - F* ln s - F* ln(F/F*) + F* ln y = -E ln(G/E) - F* ln(F/F*) + F* ln y. The sum is KL - F* g(y) = Phi > 0.
(iii) Expand at z = z*: KL ~ F* a^2 u^2/(2(1-F*)), F* g ~ F* u^2/2 with z = z*(1+u). Not sufficient:
let chi be a smooth cutoff, 1 for
z <= 1-e and 0 for z >= 1-e/2, and define F by zF'/F = chi(z)(1-z)/(1+z), with F = 4z/(1+z)^2 for z <= 1-e. Then F <= 4z/(1+z)^2 for
z <= 1, so a^2 <= 1-F holds, but KL is unbounded as z = 1-e -> 1 while g stays bounded. QED
```

## 6. Theorem 3 and the corollary

```text
Theorem 3. One group, S' = Lam + m S G, new infections i(t) = S F, force
lam(t+1) = beta sum_{tau=1..L} c_tau i(t+1-tau), c a probability vector (generation interval), G = 1 - F(lam). At an endemic
equilibrium with E = 1 - F* and elasticity a = lam F'(lam)/F(lam), put th = (1+mE)/(1+m).
If |a| < th, the equilibrium is locally asymptotically stable for every c. If a > th it is unstable for c = delta_2,
and if a < -th it is unstable for c = delta_1.
Proof. Nonzero eigenvalues other than mE satisfy 1 = a [(q-m)/(q-mE)] C(q), C(q) = sum c_tau q^{-tau}, |C| <= 1 for |q| >= 1.
|q-m|/|q-mE| on |q| = 1 is monotone in Re q and has its maximum 1/th at q = -1; by the maximum principle (the right side is analytic
in |q| > 1 and vanishes at infinity) its modulus is <= |a|/th < 1 for |q| >= 1. For c = delta_2 the polynomial q^2(q-mE) - a(q-m) equals
a(1+m) - (1+mE) > 0 at -1 and tends to -infinity, so it has a root < -1. For c = delta_1, q(q-mE) - a(q-m) equals
1 + mE + a(1+m) < 0 at -1: a root < -1. QED
Note sqrt(E) <= (1+E)/2 <= th, consistent with Theorem 2 (iii).
```

```text
Corollary. Let F(z) = z - c z^2 + o(z^2) with zF'(z)/F(z) = 1 - cz + o(z) (true for C^2).
Mixed-Poisson escape has c = E[Theta^2]/(2 (E Theta)^2) >= 1/2, with equality exactly for Poisson. If c < 1/2, there are m, b for which the
SEIR map S' = 1-m+mSG(bI), X' = mSF(bI), I' = mX has R0 > 1 and an unstable endemic equilibrium. Proof: as m -> 1,
th -> 1 - F(z)/2 = 1 - z/2 + o(z) < a for a fixed small z. Every z is an equilibrium value for a suitable b, with S* = (1-m)/(1-mE) -> 0 and
R0 = b m^2 = z/(S* F(z)) > 1. By continuity the same holds with a small probability k of staying infectious (then M0 is primitive).
```

## 7. Examples

```text
1. SEIR, F = min(bI,1) (concave, increasing), m = 9/10, b = 10, R0 = 81/10. Endemic point S = 10/81, X = 71/810, I = 71/900 (bI = 71/90 < 1).
   The characteristic polynomial q^2(q - 19/100) - (q - 9/10) is 71/100 > 0 at q = -1: unstable. The computed orbit from near it
   goes to the 2-cycle (S,X,I) = (0.19, 0, 0.1539), (0.1, 0.171, 0). There bI = 1.539 > 1, so F = 1 at every second step; the cycle attracts nearby
   interior orbits, because the smaller cohort is multiplied by b m^2 * 0.1 = 0.81 every two steps. More generally F = bI has a = 1 > th always, so every endemic point on the linear part is unstable in this SEIR map.
2. SIR, k = 0, contact reduction when prevalence is high: F = 1 - exp(-z e^{-z}), z = bI, m = 0.9, b = 60, R0 = 54. The endemic equilibrium
   z* = 3.1711 is unique, a = -2.03 < -0.941, eigenvalue modulus 2.108. The computed orbit is a 3-cycle.
3. SIR, k = 0, cooperative infection: eigenvalues have product am, so a > 1/m gives instability. If F = z - cz^2 + ... with c < 0,
   a small z* and m near 1 satisfy this with R0 > 1. F = 1 - exp(-z-2z^2), m = 0.99, b = 3: R0 = 2.97, a = 1.0279, |eigenvalues| = 1.0088.
   In contrast, for the SIR map with any k the endemic equilibrium is locally stable for all 0 <= a <= 1 (Jury test: det = m(1-mk)a + m^2 kE < 1,
   1 - tr + det = (1-mE)(1-mk) - (1-m)(1-mk)a > 0, 1 + tr + det > 0). Whether it is then global is open.
4. SIRS with Poisson escape and immunity of exactly two steps (S -> I -> R1 -> R2 -> S, one infectious step, no mortality, S+I+R1+R2 = 1):
   the endemic equilibrium is unstable for every R0 = b > 3 + e/(e-1) = 4.58198.
   Proof. t = bI*, E = e^{-t}, F = 1-E, a = tE/F. Dividing out the root 1 (conservation), the characteristic polynomial is
   p(q) = q^3 + (F-a)q^2 + Fq + F. p(0) = F > 0 and p(-F) = FE(1-t) < 0 for t > 1, so there is a real root in (-F, 0). The product of the
   moduli of all roots is F, so the other two have product of moduli > 1. At equilibrium S* = 1/(1+3F), I* = F S*, so
   b = 3t + t/(1-e^{-t}), increasing in t, equal to 3 + e/(e-1) at t = 1. QED For each fixed b above the threshold the
   instability persists for sufficiently small mortality, depending on b.
   Computed (m = 0.999): b = 4.2 settles, b = 6 oscillates with I between 0.06 and 0.47.
```

## 8. Theorem 4

```text
S' = 1-m + mSe^{-bI} + m om R, I' = mS(1-e^{-bI}) + mkI, R = 1-S-I, 0 <= k < 1.

Theorem 4. If R0 = bm/(1-mk) > 1 and
    0 <= om <= om0 with om0 strictly less than (1-m) min(1-m, c0) / (4(2+b)), om0 <= 1,
    c0 = (1-mk) I0 b^2 psi(b), psi(z) = 1/z^2 - 1/(4 sinh^2(z/2)), I0 = endemic I at om = 0,
the unique endemic equilibrium is globally stable for all starts in the simplex with S(0), I(0) > 0.
Proof. Equilibrium: S = (1-mk)/(m h_b(I)), R = m(1-k)I/(1-m(1-om)), S+I+R = 1; the left side increases in I and decreases in om, so
it is unique, exists iff R0 > 1, and I* >= I0. Write s'/s = A + del, del = m om (R-R*)/S, A = (1-m+m om R*)/(S* s) + mE(G/E). Concavity of ln:
-ln(A+del) <= -ln A - del/(A+del) = -ln A - m om (R-R*)/S'. The computation of (4) then gives
    V'-V <= -(1-m)S* g(s) + mS* Phi(I) + m om (R-R*)(S'-S*)/S'.
Let u = S-S*, v = I-I*. As g(s) >= (s-1)^2/(2 max(1,s)) and S, S* <= 1, the first term is <= -(1-m)u^2/2. Phi'' = -F* (ln h(bI))'' = -F* b^2 psi(bI), and
psi decreases (equivalent to (sinh x/x)^3 > cosh x), so the second is <= -mS*F* b^2 psi(b) v^2/2 <= -c0 v^2/2, using mS*F* = (1-mk)I*.
Finally S' >= 1-m, |R-R*| <= |u|+|v|, |S'-S*| <= (2+b)(|u|+|v|), so the last is <= 2 om (2+b)(u^2+v^2)/(1-m), and the sum is
negative off the equilibrium. V is infinite on S = 0 and I = 0, so all orbits stay compact in the interior and converge. QED

Local stability for all om in [0,1] (by the Jury test, with z = mbS*E < 1-mk): det = m(E-om)(z+mk) + mF(z+m om)
< m - m om(1-mF) - m^2 kF < 1; 1+tr+det >= (1-m om)(1+mk) > 0; 1-tr+det = (1-mk)(1-mE+m om) - z(1-m+m om) + m^2 F om > (1-mk) mF > 0.
```

**Periodic coefficients.** The method also gives a conditional statement for periodic coefficients.

```text
Proposition 5. S' = Lam_t + m_t S e^{-b_t I}, I' = m_t S(1-e^{-b_t I}) + m_t k_t I with period T, Lam_t > 0, 0 < m_t < 1, b_t > 0, k_t >= 0. Suppose a positive
T-periodic solution (S*_t, I*_t) satisfies I*_{t+1} > m_t I*_t for all t. Then it attracts every orbit with S, I > 0; so it is the only one.
Proof. V_t = [S*_t g(S/S*_t) + I*_t g(I/I*_t)]/I*_t. The computation of (4) at time t, with d_t = 1/I*_t (it satisfies
d_t = d_{t+1}(m_t k_t + m_t S*_t kap_t)) and c_t = d_t, gives
    V_{t+1} - V_t <= -S*_t (1/I*_t - m_t/I*_{t+1}) g(s) + (m_t S*_t/I*_{t+1}) Phi_t <= 0,
with equality only on the solution; apply LaSalle to the T-step map. QED
The condition says that infection never falls faster than natural mortality alone would make it fall. It holds for small periodic
perturbations of constant coefficients with R0 > 1. Existence of the periodic solution is assumed here. Nothing is claimed when the condition fails.
```

## 9. Files

- `sim/check_general.py` tests inequality (4), Lemma 1 and Theorem 1 on random models with up to three groups.
- `sim/check_threshold.py` and `sim/check_rest.py` test Theorems 2 to 4 and Proposition 5.
- `sim/boundary.py` computes the examples, the first one with exact fractions, and scans longer periods of immunity.

The scripts support the proofs; no proof depends on them.

## 10. Scope

The statements are proved above; they are not formalized. Open are global stability of the SIR map for concave F without (K), of the SIRS map for all rates of loss of immunity, and of models with incidence I/N and disease-induced death.

## References

1. S. J. Schreiber, S. Huang, J. Jiang, H. Wang. Extinction and quasi-stationarity for discrete-time, endemic SIS and SIR models. SIAM Journal on Applied Mathematics 81(5), 2195-2217, 2021. arXiv:2005.08312.
2. M. T. Meehan, D. G. Cocks, J. Müller, E. S. McBryde. Global stability properties of a class of renewal epidemic models. Journal of Mathematical Biology 78(6), 1713-1725, 2019.
3. O. Diekmann, H. G. Othmer, R. Planqué, M. C. J. Bootsma. The discrete-time Kermack-McKendrick model: a versatile and computationally attractive framework for modeling epidemics. Proceedings of the National Academy of Sciences 118(39), 2021.
