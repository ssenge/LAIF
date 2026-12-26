# Imitation dynamics: an evolutionarily stable strategy need not be globally stable

*27 December 2026*

**Model.** A population plays a symmetric game with n strategies and payoff matrix A. The state x lists the frequencies of the strategies, and the payoffs are a(x) = Ax. Players imitate others at rates that depend on payoffs through an increasing function f:

(I) x_i' = x_i [ f(a_i(x)) - Σ_j x_j f(a_j(x)) ].

For affine f this is the replicator equation. An interior evolutionarily stable strategy (ESS) is a point p with all p_i > 0, equal payoffs (Ap)_i, and zᵀAz < 0 for every z ≠ 0 with Σ z_i = 0. It is globally stable if every orbit that starts with all strategies present converges to p. For the replicator equation this always holds.

**Question.** The survey [1] lists as an open problem from [2]: are interior ESS globally stable for (I) with convex f? It states that this holds for n = 3, and that there are counterexamples for every nonconvex f. A game with an interior ESS in this sense is a strictly contractive game with an interior equilibrium. The handbook chapter [3, Section 13.7.5.1] calls it an open question whether global convergence in contractive games can be proved for imitative dynamics other than the replicator dynamic. Theorem 1 gives a negative answer for the family (I).

## 1. Results

Throughout, f maps the real line to itself and f' > 0.

**Theorem 1 (n ≥ 4).** Let f be five times continuously differentiable and not affine. For every n ≥ 4 there is a matrix A with an interior ESS for which (I) has a periodic orbit in the interior. All diagonal entries of A can be chosen equal. This includes convex f such as f(u) = eᵘ. So for n ≥ 4 the answer is no, and among these f only the replicator equation makes every interior ESS globally stable.

**Theorem 2 (n = 3, equal diagonal entries).** Let f be continuously differentiable and convex, and a₁₁ = a₂₂ = a₃₃. Then an interior ESS is globally stable.

**Theorem 3 (n = 3, all matrices).** Let f be five times continuously differentiable. Every interior ESS of every 3×3 game is globally stable for (I) if and only if f is affine or f(u) = α + γe^(ku) with γ, k > 0.

| Is every interior ESS globally stable for (I)? | before | here |
|---|---|---|
| n ≥ 4, f convex and not affine | open [1, 3] | no (f five times continuously differentiable) |
| n = 3, f convex, equal diagonal entries | yes; [1] states n = 3 without a condition on A | yes, with proof |
| n = 3, all matrices | | exactly for f affine or α + γe^(ku) |

Theorem 3 shows that for n = 3 some normalization of A matters. The reason is that adding a constant to a column of A changes neither the ESS nor the replicator equation, but it does change (I), unless f is affine or exponential.

**Explicit example for n = 3.** f(u) = u + eᵘ, p = (1/2, 1/4, 1/4), any fixed L > 8, small ε > 0, and

A = [[0, 1, -1], [-1, 0, 2], [1, -2, 0]] - L·1·(1, -1, -1) - ε(diag(p)⁻¹ - 1·1ᵀ), where 1 is the column of ones.

**Explicit example for n = 5, computed.** f(u) = e^(u/5) and A circulant with first row (-1, 10, 20, -20, -10). Here A + Aᵀ = -2I, so p = (1/5, ..., 1/5) is an interior ESS. A start near p converges to p, while starts farther away settle on an oscillation in which every strategy keeps a share of at least 0.07. This game is far from the limit used in the proof of Theorem 1. The script `sim/tube5.py` encloses the oscillation in an invariant tube that does not contain p, with error bounds for the arithmetic; it relies on the accuracy of the library functions for exp, sin, cos and eigenvalues.

**Method.** At the edge of the ESS condition the equilibrium has a pair of imaginary eigenvalues. The first Lyapunov coefficient is computed in closed form there. Where it is positive, a subcritical Hopf bifurcation produces an unstable periodic orbit around a stable ESS.

## 2. The degenerate equilibrium

```text
Notation: P = diag(p), <g,h> = sum p_i g_i h_i, products of vectors are entrywise, 1 = (1,...,1).
Let A = v 1 1^T + K + 1 c^T with c.p = 0, Kp = 0, p^T K = 0, and T = KP, acting on 1-perp (with respect to <,>).
Let beta(u) = f''(u)/f'(u). Write beta, beta' for the values at v.

Assume T = omega J on a plane E = span(e1,e2), with e1, e2 orthogonal of equal norm, T(e1+i e2) = i omega (e1+i e2),
omega > 0. For n = 3, E is all of 1-perp. For n = 4, T e3 = -nu e3, nu > 0, with e3 orthogonal to 1 and E.
(T+T^* <= 0, and it vanishes exactly on E, so p is a limit of ESS games, see 2.4.)
```

```text
2.1 Reduction. Put b = K(x-p), s = c.x = c.(x-p), so a_i = v + s + b_i. In (I) subtract f(v+s) from every f(a_i) (no change)
and divide by f'(v+s) > 0 (same orbits). The payoff function becomes

g_i = b_i + (1/2) beta(v+s) b_i^2 + (gamma/6) b_i^3 + (higher order), gamma = f'''(v)/f'(v).

Let H = sum p_i log(p_i/x_i). Then H' = sum_i (x_i - p_i) g_i.
Put x = p(1 + zeta). Then sum (x_i-p_i) b_i = <zeta, T zeta> = -nu <zeta,e3>^2/<e3,e3> (0 for n = 3).
Sections 2.1 to 2.3 use this rescaled time; it changes neither the orbits nor the sign of l in 2.4.
```

```text
2.2 Expansion. Take solutions on the centre manifold W of p (the whole simplex if n = 3), of small amplitude eta:
zeta = eta u + eta^2 m + O(eta^3), uniformly for 0 <= t <= 2 pi/omega. The equations are

u' = Tu, so u = Re(U e^{i omega t}), U = e1 + i e2 (up to phase);
m' = Tm + u Tu + (beta/2)(Tu)^2 - (multiple of 1).

By choosing the initial point on W, the free E-component of m can be set to zero, and the e3-component of m is a quadratic
function of u, hence periodic. So m is the 2 pi/omega-periodic solution, which has only the harmonics 0 and 2.
The order-eta^3 part of H' is (beta/2)<u,(Tu)^2>. It has only odd harmonics, so its mean is 0. The order-eta^4 part is

Q4 = <m,Tm> + (beta/2)<m,(Tu)^2> + beta <u Tu, Tm> + (beta'/2)(c.Pu) <u,(Tu)^2> + (gamma/6)<u,(Tu)^3>.

The last term has mean zero, since entrywise u_i = r cos(phi), (Tu)_i = u_i' = -omega r sin(phi) and cos sin^3 has mean 0.
c enters only in the fourth term, because m does not depend on c.
```

```text
2.3 The mean of Q4. Let W2 = U^2 entrywise. <1,W2> = 0. Let N = <U,conj U>, and let v+, v-, v3 be the components of W2 along the unit
vectors U/sqrt N, conj U/sqrt N, e3/|e3|. So |v+|^2 = |sum p U|U|^2|^2/N, |v-|^2 = |sum p U^3|^2/N,
|v+|^2+|v-|^2+|v3|^2 = sum p |U|^4. Also
u^2 = |U|^2/2 + Re(W2 e^{2i omega t})/2, (Tu)^2 = omega^2[|U|^2/2 - Re(W2 e^{2i omega t})/2], u Tu = (u^2)'/2.

*Harmonic 0.* The forcing of m is beta q with q = omega^2|U|^2/4 (mod 1). On E: m0 = -T^{-1} beta q, so <m0,q> = 0 and
<m0,Tm0> = 0 by skewness. On e3: m0 = beta q3/nu, and the contributions beta m0 q3 - nu m0^2 = 0. Total 0.

*Harmonic 2.* On an eigenvector of T with eigenvalue tau, with W2-component w, the amplitude is
m2 = (i omega/2 - beta omega^2/4) w/(2 i omega - tau).
For tau = i mu (mu = +-omega): the second term of Q4 gives -(beta omega^2/8) Re(m2 conj w), the third gives (beta omega mu/4) Re(m2 conj w),
<m,Tm> gives 0, and Re(m2 conj w) = (omega/2)|w|^2/(2 omega - mu). Sum:

beta omega^2 |w|^2 (2 mu - omega) / (16 (2 omega - mu)),  that is +beta omega^2|v+|^2/16 and -beta omega^2|v-|^2/16.

For tau = -nu, with D = nu^2 + 4 omega^2: D Re(m2 conj w) = (omega^2 - beta omega^2 nu/4)|w|^2, D Im(m2 conj w) = (omega nu/2 + beta omega^3/2)|w|^2.
The three terms are -(beta omega^2/8) Re, -(beta omega nu/4) Im and -(nu/2)|m2|^2. Sum:

-|v3|^2 omega^2 [ beta(omega^2+nu^2) + nu(1+beta^2 omega^2) ] / (8 D).

*The c-term.* The first harmonic of <u,(Tu)^2> is (omega^2/4) Re(V e^{i omega t}), V = sum p U|U|^2, since
u (u'/omega)^2 = -(1/8)(Ue+conj)(Ue-conj)^2 has e-coefficient U|U|^2/8. With c.Pu = Re(sigma e^{i omega t}), sigma = sum c_j p_j U_j,
the mean is (beta' omega^2/16) Re(sigma conj V).

Result:

(M)  mean Q4 = (beta omega^2/16)(|v+|^2-|v-|^2) - |v3|^2 omega^2 [beta(omega^2+nu^2)+nu(1+beta^2 omega^2)]/(8(nu^2+4 omega^2))
      + (beta' omega^2/16) Re(sigma conj V).
```

```text
2.4 Consequence (Lemma A). If (M) > 0, there are games with interior ESS p for which (I) has an interior periodic orbit.

Proof. On W the flow has the normal form rho' = l rho^3 + O(rho^4), theta' = omega + O(rho^2), with H = const rho^2 + cubic + ... and const > 0.
Over time 2 pi/omega the angle returns up to O(rho^2), so the cubic part of H changes by O(rho^5) and H changes by
2 const l rho^4 (2 pi/omega) + O(rho^5). By 2.2 the change is eta^4 (2 pi/omega) mean Q4 + O(eta^5). So l has the sign of (M), and l > 0.
Now replace K by K_eps = K - eps(P^{-1} - 1 1^T), so T_eps = T - eps on 1-perp, K_eps p = 0. For z = P zeta with sum z = 0:
z^T A z = <zeta,T_eps zeta> <= -eps <zeta,zeta>, so p is an interior ESS for eps > 0. The linearization of (I) at p is f'(v) T_eps:
the critical pair crosses the axis with speed -1 in eps (up to the factor f'(v)), and other eigenvalues stay negative.
By the Andronov-Hopf theorem with l > 0, for all small eps > 0 there is a small unstable (hyperbolic) periodic orbit around the
stable point p. It lies in the interior. QED

The lemma also holds if c depends smoothly on eps, because the linearization at p does not depend on c.
```

## 3. Proof of Theorem 1

```text
n = 4, f''(v) > 0 for some v. Let p = (1,1,8,8)/18 and
e1 = (24,24,-3,-3), e2 = (16,-16,7,-7), e3 = (7,-7,-2,2).
These and 1 are pairwise orthogonal for <,>, |e1|^2 = |e2|^2 = 72, |e3|^2 = 9, N = 144. With U = e1 + i e2:
sum p U|U|^2 = 2064, sum p U^3 = -144, sum p|U|^4 = 79904, so |v+|^2 = 29584, |v-|^2 = 144, |v3|^2 = 50176.
Let K = (omega/72)(e1 e2^T - e2 e1^T) - (nu/9) e3 e3^T. As nu -> 0 with c = 0, (M) tends to

(beta omega^2/32)(2|v+|^2 - 2|v-|^2 - |v3|^2) = (beta omega^2/32) 8704 = 272 beta omega^2 > 0.

*Equal diagonal.* The diagonal of A is v + K_jj + c_j, where K_jj = O(nu + eps). Take c_j = -K_jj + sum_i p_i K_ii.
Then c.p = 0, the diagonal is constant, and c = O(nu+eps), so the c-term in (M) is O(nu) at eps = 0. Fix a small nu with (M) > 0 and
apply Lemma A.
(For f = exp, v = 0, omega = 1, c = 0, nu = 1/20 is enough: (M) = 1840 - 6272 (1.05)^2/4.0025 > 112.)

f''(v) < 0 for some v, n = 3. Take p = (1/3,1/3,1/3), K = [[0,1,-1],[-1,0,1],[1,-1,0]] (or its transpose), c = 0. U is proportional to (1,w,w^2),
w a primitive cube root of unity, so v+ = 0, v- != 0, and (M) = -(beta omega^2/16)|v-|^2 > 0. The diagonals of K and K_eps are constant.

More strategies. Let A0 be a k x k game as above with a hyperbolic periodic orbit. Replace strategy k by q copies r = 1..q. With X the vector
of aggregated frequencies, let the first k-1 payoffs be (A0 X)_i, and copy r get (A0 X)_k - delta (y_r - mean(y)), y the frequencies of the
copies, delta > 0. For z != 0 with sum 0 the quadratic form is Z^T A0 Z - delta sum (y-part - mean)^2 < 0, so there is an interior ESS
(p_k split equally). The set y_1 = ... = y_q is invariant, and the dynamics on it is (I) for A0. So it holds a periodic orbit.
The diagonal entries of the copies are lower by delta(1-1/q). Adding this constant to the columns of the copies makes the diagonal
constant again, keeps the ESS, and changes the reduced system by O(delta). The hyperbolic periodic orbit persists for small delta.

Order of the choices: fix omega, then nu small with (M) > 0, then eps small, then delta small.
If f is not affine then f'' != 0 somewhere, so Theorem 1 follows. For affine f, (I) is the replicator equation and H is a strict global Lyapunov function. QED
```

## 4. Proof of Theorem 2

```text
*Volume.* On the interior use y_i = log(x_i/x_n), i < n. Then y_i' = f(a_i) - f(a_n), and since dx_k/dy_i = x_k(delta_ki - x_i),
the divergence in y is, for every n,

div = sum_{i=1}^n x_i f'(a_i) (a_ii - a_i).

Let a_ii = d. Since f' is nondecreasing, f'(a)(d-a) <= f'(d)(d-a). So div <= f'(d)(d - x.Ax). The function x.Ax is strictly concave on the simplex
(negative definite form) and equals d at the vertices, so x.Ax > d in the interior and div < 0. For n = 3, Green's theorem
excludes interior periodic orbits.

*Boundary.* Let V = prod x_i^{p_i}. Then V'/V = sum p_i f(a_i) - sum x_i f(a_i). At a boundary rest point q all a_i with q_i > 0 equal q.Aq, so
V'/V = sum p_i f((Aq)_i) - f(q.Aq) >= f(p.Aq) - f(q.Aq) > 0, by Jensen and p.Aq > q.Aq. For n = 3, on an edge the payoff difference of the two strategies is
affine and not identically 0 (the form is negative definite), so every boundary orbit converges to a rest point. By the average
Lyapunov function theorem (Hofbauer; Hutson) the boundary is a repeller: omega-limits of interior orbits are compact subsets of the interior.

*Conclusion.* p is the only interior rest point: an interior rest point has equal payoffs, hence is a Nash equilibrium, and an
interior ESS is the only one. p is asymptotically stable: H' = f'(v) z^T A z + o(|z|^2), z = x-p.
Let O be the omega-limit set of an interior orbit. If p is in O, the orbit converges to p. If not, O is a compact interior set without rest points, so it is a periodic orbit
by Poincare-Bendixson, which is excluded. QED
```

## 5. Proof of Theorem 3

```text
*If.* For affine f see above. For f = alpha + gamma e^{ku}, adding c_j to column j multiplies f(a_i) - alpha by e^{k c.x}, so (I) only
changes its speed, and the ESS stays an ESS. So the diagonal can be made 0, and Theorem 2 applies.

*Only if.* If f'' < 0 somewhere, Section 3 gives a counterexample with n = 3. Let f'' >= 0. If beta' = (log f')'' vanishes identically, then f' = C e^{ku}, with k >= 0 because f'' >= 0,
so f is affine or of the stated form. Otherwise take v with beta'(v) != 0, p = (1/2,1/4,1/4), U = (1, -1+i sqrt2, -1-i sqrt2),
so sum pU = sum pU^2 = 0, N = 2, V = sum p U|U|^2 = -1, sum p U^3 = 3, |v+|^2 = 1/2, |v-|^2 = 9/2.
K = [[0,1,-1],[-1,0,2],[1,-2,0]] has Kp = 0, p^T K = 0 and T U = i omega U with omega = 1/sqrt2.
Take c = -L (1,-1,-1), so c.p = 0 and sigma = -L sum p_j (1,-1,-1)_j U_j = -L. Then

(M) = omega^2 ( -beta/4 + beta' L/16 ),

which is positive if L beta' > 4 beta. Such a real L exists. Lemma A gives the periodic orbit.
For f = u + e^u at v = 0: beta = 1/2, beta' = 1/4, so L > 8. QED
```

## 6. Files

- `sim/lyap_exact.py` computes the coefficient (M) a second way, by projection onto the critical eigenvectors, in exact arithmetic for n = 4 and to 50 digits for n = 3.
- `sim/check.py` checks the numbers of Section 3 exactly and compares (M) with integrated orbits.
- `sim/example5.py`, `sim/cycles.py` and `sim/tube5.py` belong to the example with n = 5. No theorem depends on them.

## 7. Scope

The proofs are not formalized. The theorems of Hopf, the centre manifold theorem, the average Lyapunov function theorem and the Poincaré-Bendixson theorem are used as known. The periodic orbits of Theorem 1 are small and unstable, and the games are near the boundary of the ESS condition. Less smooth f is not covered by Theorems 1 and 3. Conditions on A and f that restore global stability for n ≥ 4 are open.

## References

1. J. Hofbauer, K. Sigmund. Evolutionary game dynamics. Bulletin of the American Mathematical Society 40, 479-519, 2003. doi:10.1090/S0273-0979-03-00988-1. The question is at the end of Section 3.2.
2. J. Hofbauer. Imitation dynamics for games. Preprint, cited in [1].
3. W. H. Sandholm. Population games and deterministic evolutionary dynamics. Handbook of Game Theory, Volume 4, Chapter 13, 2015.
