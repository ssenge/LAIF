# Proofs for finite p: the factor Delta can be removed

Reference numbers are those of the [README](../README.md). "(105)" is the bound asked for in [1, Open question 9.1]: E tau_p(eps; f0) >= c_p n osc(f0)/||S f0 - f0||_inf for 0 < eps <= osc(f0)/2.
For p = infinity it fails, see [PROOFS.md](PROOFS.md).

Notation. G = (V,E) finite connected graph, n = |V| >= 2. m_p(y) is the minimizer of sum |x - y_v|^p. S f is the synchronous update,
R = osc(f0) > 0, psi = ||S f0 - f0||_inf (> 0 by [1, proof of Theorem 5.1]). One step updates one uniformly chosen vertex.
phi(s) = |s|^{p-1} sgn(s); it is strictly increasing, and x = m_p(y) iff sum_v phi(y_v - x) = 0.

## Statements

**Theorem 1.** Let 1 < p < infinity. For every finite connected graph, every nonconstant f0 and 0 < eps <= R/2,

    E tau_p(eps; f0) >= n R / (16 e K_p psi),
    K_p = e + 6/(p-1)                     for 1 < p < 2,
    K_p = (p-1) 6^{p-2} + e^{p-1}         for p >= 2.

No Delta and no logarithm. So (105) holds with c_p = 1/(16 e K_p). K_p is at most exponential in p as p -> infinity and of order
1/(p-1) as p -> 1. By Corollary A' of [PROOFS.md](PROOFS.md), c_p -> 0 as p -> infinity is unavoidable.

**Corollary 2.** For 1 < p < infinity, with kappa_p(G) = inf{||Sf - f||_inf : osc f = 1}: T_p(G,1/2) >= n/(16 e K_p kappa_p(G)),
which is the bound (107) of [1] without the factor Delta.

**Corollary 3 (all trees).** For 1 < p < infinity and every nontrivial finite tree, with T_G the parameter (60) of [1],

    c_p n max(log n, T_G) <= T_p(G,1/2) <= C_p n T_G log(en) * (log(en)^{1/(p-1)} if p < 2, 1 if p >= 2).

So T_G gives the worst-profile consensus time up to logarithms on trees of arbitrary degree. In [1] this is shown
with T_G/Delta in place of T_G in the lower bound.

## The comparison lemma

**Lemma 4.** Let 1 < p < infinity, let z in R^d have m_p(z) = 0, and put s = 1 if p < 2, s = p-1 if p >= 2. Define

    beta_v = phi(z_v) - phi(z_v - s) > 0,   alpha_v = beta_v / sum_w beta_w.

Then for every h in R^d:  m_p(z + h) <= log( K_p sum_v alpha_v e^{h_v} ).

The point is that the probability weights alpha depend on z only, not on h, and that the constant stands inside the logarithm.

*Proof.* Two bounds on increments of phi.

(a) If g <= -s, then phi(z_v + g) - phi(z_v) <= -beta_v. This is monotonicity of phi.

(b) If g > 0, then phi(z_v + g) - phi(z_v) <= A_p beta_v e^g, with A_p = 6/(p-1) for p < 2 and A_p = (p-1)6^{p-2} for p >= 2.
Proved below.

If -s < g <= 0 the increment is <= 0. Note K_p = A_p + e^s. Let x be the right side of the lemma and g_v = h_v - x. Then
sum_v alpha_v e^{g_v} = 1/K_p. By Markov the alpha-mass of {g_v > -s} is at most e^s/K_p, so {g_v <= -s} has mass >= 1 - e^s/K_p. Hence

    sum_v [phi(z_v + g_v) - phi(z_v)] <= (sum_w beta_w) [ A_p/K_p - (1 - e^s/K_p) ] = 0.

Since sum phi(z_v) = 0, we get sum_v phi(z_v + h_v - x) <= 0, that is m_p(z+h) <= x. QED

*Proof of (b), p >= 2.* Let z real, s = p-1 >= 1.
Lower bound: phi(z) - phi(z-1) >= 6^{2-p}(|z|+1)^{p-2}. Indeed the left side is always >= 2^{2-p} (for z in [0,1] it is
z^{p-1} + (1-z)^{p-1}, by convexity at least the value at 1/2; its derivative (p-1)(|z|^{p-2} - |z-1|^{p-2}) is >= 0 for z > 1/2 and <= 0 for
z < 1/2). If |z| <= 2, then (|z|+1)/3 <= 1 gives the claim. If |z| >= 2, then on [z-1,z] the absolute value is >= |z|-1 >= (|z|+1)/3,
so the left side is >= (p-1)3^{2-p}(|z|+1)^{p-2} >= 6^{2-p}(|z|+1)^{p-2}.
By homogeneity beta = phi(z) - phi(z-s) = s^{p-1}[phi(z/s) - phi(z/s - 1)] >= 6^{2-p} s (|z|+s)^{p-2}.
Upper bound: phi(z+g) - phi(z) = (p-1) int_0^g |z+r|^{p-2} dr <= (p-1) g (|z|+g)^{p-2} <= (p-1) g (|z|+s)^{p-2}(1+g/s)^{p-2}.
The quotient is at most 6^{p-2} (p-1)(g/s)(1+g/s)^{p-2} <= 6^{p-2}(p-1)(1+g/s)^{p-1} <= 6^{p-2}(p-1)e^g, since (1+g/s)^s <= e^g.

*Proof of (b), 1 < p < 2.* Here s = 1, and beta >= (p-1)(|z|+1)^{p-2}, since |r| <= |z|+1 on [z-1,z] and the exponent is negative.
Let D(g) = phi(z+g) - phi(z), and let g >= 1.
- |z| >= 2g: on [z,z+g] the absolute value is >= |z|/2, so D <= (p-1)2^{2-p} g |z|^{p-2}; and |z|+1 <= 3|z|/2, so
  beta >= (p-1)(3/2)^{p-2}|z|^{p-2}. Quotient <= 3^{2-p} g <= 3g.
- |z| < 2g: D <= 2^{2-p} g^{p-1}. (If z and z+g have the same sign, D <= g^{p-1} by subadditivity of r^{p-1}. Otherwise D = a^{p-1} + b^{p-1}
  with a+b = g, and concavity applies.) Also |z|+1 <= 3g, so beta >= (p-1)(3g)^{p-2}. Quotient <= 6^{2-p} g/(p-1) <= 6g/(p-1).

So D(g) <= 6g beta/(p-1) <= (6/(p-1)) beta e^g for g >= 1, as g <= e^g. To cover 0 < g < 1 use D(g) <= D(1) <= 6 beta/(p-1). QED

*Steering.* The derivative weights |y_v - m|^{p-2} can change completely along the way, also for p < 2 where one neighbour can carry
nearly all of it. The lemma avoids them: it uses increments of phi over a fixed length s (of order psi after scaling), which are
positive, finite and not affected by h. For p = infinity no constant K works for all d:
take z = (1,...,1,-1) and h = 2e_v with v among the d-1 equal entries. The shift is 1 for each such v, but for every choice of probability weights
some v has alpha_v <= 1/(d-1), and then log(K sum alpha e^h) <= log(K(1 + e^2/(d-1))). Scaling h and z by H gives shift H against
log(K(1 + e^{2H}/(d-1))), which is smaller once H > log(2K) and d >= e^{2H} + 1.

## Proof of Theorem 1

Fix f0. For each vertex u let m_u = (S f0)(u) and z^u_v = (f0(v) - m_u)/psi for v ~ u. Then m_p(z^u) = 0; let alpha^u be the weights of Lemma 4.
Define W_0 = 1 on V, and when u is updated at step t,

    W_t(u) = e K_p sum_{v~u} alpha^u_v W_{t-1}(v),      other coordinates unchanged.

*Claim: f_t <= f0 + psi log W_t.* True at t = 0. At an update of u, monotonicity, translation and scaling of m_p and Lemma 4 give

    f_t(u) <= m_p( (f0(v) + psi log W_{t-1}(v))_{v~u} ) = m_u + psi m_p( z^u + log W_{t-1} )
           <= m_u + psi log( K_p sum alpha^u_v W_{t-1}(v) ) <= f0(u) + psi + psi log( K_p sum alpha^u_v W_{t-1}(v) ) = f0(u) + psi log W_t(u).

*Growth.* The recursion for W is linear with fixed coefficients, and the vertex chosen at step t is independent of W_{t-1}. With
B_t = max_u E W_t(u),

    E W_t(u) = (1 - 1/n) E W_{t-1}(u) + (1/n) e K_p sum_v alpha^u_v E W_{t-1}(v) <= (1 + (e K_p - 1)/n) B_{t-1}.

So B_t <= exp(e K_p t/n), and by Jensen E f_t(u) <= f0(u) + psi log E W_t(u) <= f0(u) + e K_p psi t/n.

Apply this to -f (the dynamics commutes with f -> -f, and psi, R are the same): E f_t(u) >= f0(u) - e K_p psi t/n.

*Conclusion.* Let f0(a) - f0(b) = R and t = floor( nR/(8 e K_p psi) ). Then E osc(f_t) >= E f_t(a) - E f_t(b) >= R - 2 e K_p psi t/n >= 3R/4.
As osc(f_t) <= R, with q = P(osc(f_t) > R/2) we have 3R/4 <= qR + (1-q)R/2, so q >= 1/2. The oscillation is nonincreasing, so tau_p(eps) > t
on this event for each eps <= R/2, and E tau_p(eps) >= (t+1)/2 >= nR/(16 e K_p psi). QED

*Remarks.* (i) The proof gives the pointwise bound |E f_t(u) - f0(u)| <= e K_p psi t/n. (ii) It works unchanged for positive
edge weights c_uv in the local energy sum_v c_uv |x - y_v|^p (put c_uv into beta), with the same K_p. (iii) It uses only that the chosen vertex is
independent of the past and has each label with probability <= 1/n; steps in which no vertex is chosen are allowed.

## Proof of the corollaries

Corollary 2: take f0 with osc 1 and ||S f0 - f0|| -> kappa_p (values in [0,1]) in Theorem 1 with eps = 1/2.

Corollary 3: the proof of Theorem 7.6 of [1] constructs, for each finite tree and 1 < p < infinity, f0 in [0,1]^V with osc 1 and
||S f0 - f0||_inf <= 1/T_G ([1, (92)]), for every degree; Delta enters only through Theorem 5.1. Theorem 1 gives E tau_p(1/2; f0) >= n T_G/(16 e K_p).
The log n term is the coupon bound of [1, Section 5], and the upper bound is [1, Corollary 7.5]. Both are quoted, not reproved here.
