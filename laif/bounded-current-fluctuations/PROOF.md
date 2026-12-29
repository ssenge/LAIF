# When are current fluctuations bounded by J coth(A/2)?

Numbers in square brackets refer to the list at the end.
Labels: PROVED (written proof here, using cited standard theorems where named), NUMERICAL, OPEN.

## 0. Setting

**The bound.** Z_t = net number of particles transferred from the left to the right reservoir up to time t, J = lim <Z_t>/t, Var = lim Var(Z_t)/t, A = affinity (the driving force).
[1] conjectures, for one-dimensional driven transport systems, 2D/J <= coth(A/2) with 2D = Var, that is
   **Var <= J coth(A/2).**
Equality holds for exchange between two reservoirs at constant rates W+ and W-, where J = W+ - W-, Var = W+ + W-, A = ln(W+/W-).
Proved in [1]: ballistic free fermions, and the symmetric exclusion chain with any number of sites and arbitrary boundary rates. [1] names repulsion between the particles as the origin of the bound.

**Diffusive setting.** Diffusivity D(rho) > 0 continuous, mobility sigma(rho) >= 0 continuous, length 1 (all rates multiplied by the system length), no bulk field.
Reservoir densities rho_a (at x = 0) >= rho_b (at x = 1). Put u(rho) = int D d rho and s(u) = sigma(rho). U = closed interval of values of u; s > 0 inside U. a = u(rho_a), b = u(rho_b).
- J = a - b, I = int_b^a du/s(u) (possibly infinite), A = 2I (the chemical potential f' satisfies f'' = 2D/sigma).
- V = (1/J) int_b^a s(u) du. This is the known variance [2]; see also Theorem 5.
- **Condition (R):** |s(u)-s(v)| <= 2|u-v| on U. For sigma in C^1 this is **|sigma'(rho)| <= 2 D(rho)**, since ds/du = sigma'/D.
- Comparison function: E(l) = W+(e^l - 1) + W-(e^-l - 1), W+ = J/(1-e^{-2I}), W- = J/(e^{2I}-1). E'(0) = J, E''(0) = J coth I. For a = b: W+ = W- = s(a)/2.
- Static function (additivity formula [2]): mu_add(l) = sup [ l j - int_0^1 (j+u')^2/(2 s(u)) dx ] over j in R and profiles u in W^{1,1}([0,1];U), u(0) = a, u(1) = b.
- Full function: mu_full(l) = limsup_T (1/T) sup [ l iint j - iint (j+u_x)^2/(2s(u)) dx dt ] over space-time paths on [0,1]x[0,T] with u in L^2(0,T;H^1), values in U, j in L^2,
  d_t rho + d_x j = 0 (weakly), u = a, b at the ends. When U is compact this class contains the static profiles of finite cost, so mu_add <= mu_full.
(Where s = 0 the cost density is 0 if j+u' = 0 and infinite otherwise.)

The statements below concern these functions. The step from a microscopic process to mu_full is a large deviation principle, to be established model by model; it is not proved here. For the variance one needs in addition the exchange of the limits (time and size to infinity, l to 0).

**Units.** The current is counted in particles. For carriers of size e, (R) reads |sigma'| <= 2eD.

## 1. Lemma (end-point estimate). PROVED

Under (R), for a > b: 2W- <= s(a) <= 2W+. For a < b the same formulas define W+- > 0 and 2W+ <= s(a) <= 2W-.

Proof. Let a > b. By (R), s(a) - 2(a-u) <= s(u) <= s(a) + 2(a-u). The right part gives I >= (1/2) ln((s(a)+2J)/s(a)), that is s(a) >= 2J/(e^{2I}-1). The left part gives, if s(a) > 2J,
I <= (1/2) ln(s(a)/(s(a)-2J)), that is s(a) <= 2J/(1-e^{-2I}). If s(a) <= 2J the last inequality is trivial. For a < b reflect u -> -u; this exchanges W+ and W-. QED
If I is finite, equality on the left (right) forces s(u) = s(a) + 2(a-u) (resp. s(a) - 2(a-u)) on [b,a].

## 2. Theorem 1 (variance, diffusive systems). PROVED

(i) If (R) holds on [b,a], then V <= J coth I. If s vanishes at an end point, then I is infinite and the statement is V <= J.
(ii) If I is finite, equality holds if and only if s is affine with slope 2 or -2 on [b,a]. If I is infinite, V = J if and only if s = 2(u-b) or s = 2(a-u) on [b,a].
(iii) If s is differentiable at a point u0 inside U and |s'(u0)| > 2, the bound fails for every pair b < a with b <= u0 <= a and a - b small enough.
     Hence for sigma in C^1: the bound holds for all pairs of reservoirs **if and only if |sigma'| <= 2D everywhere**.
(iv) If s is C^1 with s' >= 2 on all of [b,a], or s' <= -2 on all of [b,a], then V >= J coth I.

Proof. (i) Fix b with s(b) > 0, let a vary, F(a) = J^2 coth I - int_b^a s. With J' = 1 and I' = 1/s(a), where s(a) > 0,
   s(a) F'(a) = 2 J s(a) coth I - J^2/sinh^2 I - s(a)^2 = J^2 - (s(a) - J coth I)^2.
Since 2W+- = J(coth I +- 1), the Lemma says |s(a) - J coth I| <= J. So F' >= 0. As a -> b, J coth I -> s(b) and F -> 0. Hence F >= 0.
If s(b) = 0 then s(u) <= 2(u-b), so I = infinity and int s <= J^2; the same for s(a) = 0.
(ii) For finite I, F(a) = 0 forces F' = 0 on (b,a), and by continuity one of the equality cases of the Lemma at a; conversely both affine cases give F' = 0. For infinite I the claim is read off from int s <= J^2.
(iii) Let d = a - b and m = mean of s over [b,a]. Since s = s(u0) + s'(u0)(u-u0) + o(d), the variance of s over the interval is s'(u0)^2 d^2/12 + o(d^2). So
J/I = m - s'(u0)^2 d^2/(12 s(u0)) + o(d^2) and J coth I = J/I + J I/3 + O(d^4), hence
   J coth I - V = (d^2/(12 s(u0))) (4 - s'(u0)^2) + o(d^2) < 0.
If (R) fails for s in C^1, then |s'| > 2 at some interior point.
(iv) If s' >= 2 then s(u) <= s(a) - 2(a-u), and s(b) >= 0 gives s(a) >= 2J. For s(b) > 0, I >= (1/2) ln(s(a)/(s(a)-2J)), so s(a) >= 2W+ and F' <= 0. For s(b) = 0, I is infinite and int s >= J^2.
For s' <= -2 and s(a) > 0: s(u) >= s(a) + 2(a-u), so s(a) <= 2W- and F' <= 0. For s(a) = 0: int s >= J^2. QED

**Examples** (D = 1). Exclusion, sigma = 2r(1-r): (R) holds. Independent particles, sigma = 2r: equality. Zero-range processes: s = 2u in the variable u = fugacity, equality, whatever the sign of the interaction.
Inclusion process, sigma = 2r(1+r): sigma' > 2 for r > 0, so V > J coth(A/2) for every pair of different densities.

## 3. Theorem 2 (all real l, static function). PROVED

Let (R) hold on U, a >= b in U. Then **mu_add(l) <= E(l) for all real l**. By Legendre transform the static rate function of the current is at least that of the constant-rate exchange, at every current.
For sigma in C^1 the following are equivalent: (R); the variance bound for all pairs; mu_add <= E for all pairs and all l.
(If the variance bound fails, so does mu_add <= E near l = 0, by the lower bound in the proof of Theorem 5.)

**3.1 Identity.** Regard E as a function of l and of the left end u, b fixed, u above or below b. A prime is d/du; w = e^-l. For u != b: W+' - W-' = 1 and (ln(W+/W-))' = 2/s, so s = 2W+W-/(W- W+' - W+ W-'). Then
   **E_l E_u - (s/2) E_u^2 - E = -(s/2) (W+' W-')/(W+ W-) E^2.**          (*)
Proof. E = (e^l-1)(W+ - W- w), E_u = (e^l-1)(1 + W-'(1-w)), E_l = W+/w - W- w. The left side is ((1-w)^2/w^2) G(w) with
G = W+ + W-'(W+ - W- w^2) - (s/2)(1+W-'(1-w))^2. Inserting s, the coefficients of 1, w, w^2 in G are -s W+'W-' W+/(2W-), s W+'W-', -s W+'W-' W-/(2W+).
So G = -(s W+'W-'/(2W+W-)) (W+ - W- w)^2. QED
(For the optimal profile itself the relation mu = mu_l mu_u - (s/2) mu_u^2 is the Hamilton-Jacobi equation of the static problem.)

**3.2 Sign.** W+' = (W+/(u-b))(1 - 2W-/s), W-' = (W-/(u-b))(1 - 2W+/s). By the Lemma, on both sides of b: 0 <= W+' <= 1, -1 <= W-' <= 0. So the right side of (*) is >= 0:
   (s/2) c^2 - E_l c + E <= 0  for c = E_u.          (**)
Also c = (e^l-1)(W+' - W-' w) is e^l - 1 times a weighted mean of 1 and w; so c has the sign of l and |c| >= 1 - e^{-|l|}.

**3.3 A feedback test function.** Let s(b) > 0 first. Let j be real and u an admissible profile of finite cost; then u' is in L^2. For any Lipschitz p with p(0) = 0, p(1) = l, by y^2/(2s) >= p'y - s p'^2/2 with y = j+u',
   l j - int (j+u')^2/(2s) <= int L dx,  L = s(u) p'^2/2 - u' p'.
Here p may depend on u. (If s is bounded along u, p in H^1 is enough: then s p'^2 is integrable and y is in L^2.) Put q = l - p and solve
   q'(x) = -E_u(q; u(x))/(1-x),  q(0) = l.
The right side is measurable in x and locally Lipschitz in q, so a solution exists on [0,1), with |q| decreasing. From |E_u| >= 1 - e^{-|q|}: e^{|q(x)|} - 1 <= (1-x)(e^{|l|}-1), so |q(x)| <= C(1-x), p(1) = l and p' is bounded.
Let Phi(x) = E(q(x);u(x))/(1-x) and c = E_u, p' = c/(1-x). Then
   (1-x)^2 (L + Phi') = s c^2/2 - (1-x)u' c + E + (1-x)u' E_u - E_l c = s c^2/2 - E_l c + E <= 0.
**The velocity u' of the profile cancels.** So nothing is assumed about the profile: it may leave [b,a] (inside U) and need not be monotone.
Integrate to 1-e and take p linear on [1-e,1]. With q = q(1-e), u_e = u(1-e), S = max s(u(x)):
   int_{1-e}^1 L <= S q^2/(2e) + (u_e - b) q/e <= C^2 S e/2 + E(q;u_e)/e,
because E(.;u_e) is convex with slope u_e - b at 0. So int_0^1 L <= Phi(0) + O(e) = E(l;a) + O(e). Let e -> 0.

**3.4 Points where E is not C^1 in u.** By 3.2, W+- are Lipschitz in u; they are C^1 except at u = b and at end points of U with s = 0. Let u* be such a point. At almost every x with u(x) = u* one has u'(x) = 0, and by the Lipschitz property
replacing u(x+h) by u* changes E by o(h); so Phi' = E_l q'/(1-x) + E/(1-x)^2 there, and the computation of 3.3 needs only (**) for the value c used to define E_u at u*. Admissible choices, with |c| >= 1 - e^{-|l|} and the sign of l:
- u* = b: W+ = W- = s/2. For any W+' in [0,1] and W-' = W+' - 1: G = -(s/2) W+'W-'(1-w)^2 >= 0.
- u* = upper end, s = 0: W- = 0, E = K(e^l-1), K = u*-b; c = e^l-1 gives E_l c - E = K(e^l-1)^2 >= 0.
- u* = lower end, s = 0: E = K(e^-l-1), K = b-u*; c = 1-e^-l gives E_l c - E = K(1-e^-l)^2 >= 0.

**3.5 The case s(b) = 0.** If b is the lower end of U: E = (u-b)(e^l-1), c = e^l-1, and E_l c - s c^2/2 - E = (e^l-1)^2 (u-b-s/2) >= 0 by (R). If a = b is the upper end of U: E = (b-u)(e^-l-1), c = 1-e^-l,
and E_l c - s c^2/2 - E = (1-e^-l)^2 (b-u-s/2) >= 0. The rest is unchanged. QED

**Equality.** If s = 2u + const or const - 2u on a U that contains the optimal profile (for instance the half-line s >= 0), then mu_add = E for all l: independent particles, resp. holes. Conversely, if s(b), s(a) > 0, a > b and mu_add = E near l = 0,
then mu_add''(0) = V by Theorem 5, so V = J coth I and s is affine with slope 2 or -2 on [b,a].

## 4. The full space-time function

**Theorem 3. PROVED.** Let U be compact. (This excludes a half-line of densities, as for independent particles.)
(a) If s is concave in u and (R) holds, then mu_full(l) <= E(l) for all real l. For D in C^1, sigma in C^2, concavity in u is the condition sigma'' D <= sigma' D'.
(b) If (R) holds, let s^ be the least concave majorant of s on U and I^ = int_b^a du/s^ <= I. Then mu_full <= E_{J,I^}, the comparison function with J and I^.

Proof. (a) Given a path on [0,T], let ubar(x) be the time average of u and p(x) the test function of 3.3 built from ubar. Then |p| <= |l| and p' is bounded, and
   l iint j - cost <= iint [s(u)p'^2/2 - u_x p'] dx dt + (l iint j - iint p' j).
Integrating by parts in x with d_x j = -d_t rho, the last bracket is a time derivative of quantities bounded by 4|l| max|rho|, hence O(1) in T.
By concavity of s and Jensen in t, the first term is <= T int [s(ubar)p'^2/2 - ubar' p'] <= T E(l).
(b) The cost decreases when s is replaced by s^ >= s, so mu_full[s] <= mu_full[s^]. s^ equals s at the ends of U, and s^ <= s(left end) + 2(u - left end), similarly on the right; so its slopes lie in [-2,2]. Apply (a). QED

**Remark 4 (additivity, standard).** Under the concavity condition of Theorem 3(a) the additivity formula is known to be exact, mu_full = mu_add [3]. It is not used here. Without such a condition mu_full can be larger than mu_add (dynamical phase transitions).

**Theorem 5 (second order at l = 0). PROVED.** Let s be Lipschitz on U with s > 0 on [b,a], a > b. Then mu_add(l) = lJ + (l^2/2)V + O(|l|^{5/2}) as l -> 0. If U is compact, the same holds for mu_full.
So the variance statement of Theorem 1 holds for the full function, without additivity and without concavity.

Proof. Let ub(x) = a - Jx, v = u - ub, K = Lipschitz constant of s, M = max(K, max_{[b,a]} s); then s(u) <= s(ub) + K|v| and s(u) <= M(1+|v|).
*Upper bound.* Let tau(v) = sign(v) ln(1+|v|), theta = |l|^{-1/2}, and p = l x + l^2 theta tau(u - ub(x)). It has the right end values and p_x is in L^2, which is enough for the duality step of 3.3, since u is bounded. The time term iint p d_t rho is O(1) in T for fixed l and compact U, since tau(u(rho)-ub(x)) d_t rho is a time derivative.
Put W = sqrt(1+|v|) - 1; W vanishes at both ends, |v| = 2W + W^2, 4W_x^2 = v_x^2/(1+|v|), and N = (int W_x^2)^{1/2} >= pi (int W^2)^{1/2}. At fixed time, using int v_x = 0 and int tau'(v) v_x = 0,
   int [s p_x^2/2 - u_x p_x] = lJ + (l^2/2) int s(u) + l^3 theta int s tau' v_x + (l^4 theta^2/2) int s tau'^2 v_x^2 - 4 l^2 theta N^2.
The terms are bounded as follows, C depending on K and M only: (l^2/2) int s(u) <= (l^2/2)V + C l^2 (N + N^2); s tau' <= M and |v_x| = 2(1+W)|W_x| bound the third by C|l|^{5/2}(N + N^2); s tau'^2 v_x^2 <= 4M W_x^2 bounds the fourth by C|l|^3 N^2.
The last one is -4|l|^{3/2}N^2. For small |l| the N^2 terms are <= -2|l|^{3/2}N^2 in total, and C l^2 N - 2|l|^{3/2}N^2 <= C' |l|^{5/2}.
*Lower bound.* Take the static profile u = ub + l g, g' = s(ub) - V, g(0) = g(1) = 0, and j = J + lV: the value is lJ + l^2 V - (l^2/2) int s(ub)^2/s(u) dx = lJ + (l^2/2)V + O(|l|^3), and + o(l^2) if s is only continuous. QED

**OPEN.** mu_full <= E for all l under (R) alone, without concavity.

## 5. Finite systems: exclusion, independent particles, inclusion on finite graphs

Finite connected graph with sites x = 1..n and conductances c_xy = c_yx >= 0; couplings Ga_x, Gb_x >= 0 to reservoirs a and b, neither identically zero. kappa = -1: exclusion, 0: independent, +1: inclusion. Rates:
x -> y: c_xy eta_x(1+kappa eta_y);  reservoir r -> x: Gr_x rho_r(1+kappa eta_x);  x -> reservoir r: Gr_x(1+kappa rho_r) eta_x.
(If the site graph splits into several pieces, they are independent; all quantities below add up, and pieces touching only one reservoir contribute nothing. So connectedness is no restriction.)
phi = harmonic function with phi(a) = 1, phi(b) = 0; R = effective resistance between a and b; Delta = rho_a - rho_b. A = ln[rho_a(1+kappa rho_b)/(rho_b(1+kappa rho_a))], mean density rho_x = rho_b + Delta phi_x, J = Delta/R, and
   J coth(A/2) = (rho_a + rho_b + 2 kappa rho_a rho_b)/R.

**Theorem 6 (all cumulants, exclusion). PROVED.** Let kappa = -1 and om(l) = rho_a(1-rho_b)(e^l-1) + rho_b(1-rho_a)(e^-l-1) > -1. The scaled cumulant generating function is mu(l) = f(om(l)), with f depending only on the graph and the couplings, and
   **f is concave on (-1,infinity), f(0) = 0, f'(0) = 1/R; hence mu(l) <= om(l)/R = E(l) for all real l,**
where E belongs to the constant-rate exchange with the same J and A. The inequality is strict, mu(l) < E(l), whenever om(l) != 0. Moreover (-1)^{k-1} f^(k)(0) >= 0 for all k >= 1, and f''(0) < 0. In particular Var <= J coth(A/2), strictly if rho_a != rho_b.
For chains the dependence on om alone was seen to third order in [4]; [5] proves it for the whole spectrum with the same invariant, points to an earlier remark, and gives an exact formula for f. To our knowledge, new here are concavity, the bound and general graphs.

Proof. *Dependence on om.* The tilted generator is sum c_xy(P_xy - 1) + sum_x Ga_x(X_x - 1) + sum_x Gb_x(Y_x - 1), where P_xy exchanges two sites and X = (1-rho_a, rho_a e^l)^T (1, e^-l), Y = (1-rho_b, rho_b)^T (1,1) are rank-one 2x2 matrices of trace 1.
Conjugation by G x ... x G, G in GL2, fixes P_xy. So the characteristic polynomial is a polynomial in the entries of (X,Y), invariant under simultaneous conjugation. If tr XY is not 0 or 1, the pair is determined up to conjugation by tr XY; in particular it is conjugate to the pair
X_t = [[0,0],[t,1]], Y = [[1,1],[0,0]] with t = tr XY, which is the case rho_a = 1, rho_b = 0, e^l = t. Such pairs are dense among all pairs of rank-one matrices of trace 1, so by continuity the characteristic polynomial is that of (X_t,Y) for t = tr XY always. Here
tr XY = (1-rho_a+rho_a e^l)(1-rho_b+rho_b e^-l) = 1 + om > 0. mu is the largest real eigenvalue. So mu(l) equals the value for rho_a = 1, rho_b = 0, e^{l1} = 1 + om(l). This defines f.
*Concavity.* Let rho_a = 1, rho_b = 0. Count exits to b instead of entries from a (this conjugates the tilted generator, so the spectrum is the same); Z_T >= 0. Start empty. Discretise time in steps e. In each step, one after the other, exchange the pair xy with probability c_xy e, exchange x with a new occupied auxiliary site
with probability Ga_x e, and exchange x with a new empty auxiliary site with probability Gb_x e. The initial configuration is deterministic, and each operation has the form (1-p)Id + p(exchange), which preserves the strong Rayleigh property (the generating polynomial has no zero with all variables in the upper half-plane) [6]. Z_T is the number of particles on the initially empty auxiliary sites,
so its generating function has only real zeros: E z^Z = prod_i (1 + p_i(z-1)), 0 <= p_i <= 1. Thus ln E z^Z is concave in z > 0. As e -> 0 the law converges to that of the continuous-time process, with generating functions, because the number of attempted exits has uniformly bounded exponential moments.
So T^-1 ln E z^{Z_T} is concave in z > 0, and so is its limit f(z-1) (Perron-Frobenius; the tilted generator is irreducible on a connected graph). f'(0) = J at densities 1, 0, which is 1/R. Concavity gives f(om) <= om/R; and om(l)/R = E(l), since rho_a(1-rho_b)/R and rho_b(1-rho_a)/R have difference J and ratio e^A.
(This representation of currents as sums of independent yes/no variables is known for the closed infinite system [7], [8].)
*Derivatives.* For |z-1| < 1 the functions T^-1 ln E z^{Z_T} are, in the limit e -> 0, analytic and bounded on compact sets uniformly for T >= 1 (T^-1 sum p_i = T^-1 E Z_T is bounded). By Vitali's theorem their derivatives converge: (-1)^{k-1} f^(k)(0) = (k-1)! lim_T lim_{e->0} T^-1 sum_i p_i^k >= 0 (the p_i depend on T and e).
If f''(0) = 0, then 0 <= p_i^k <= p_i^2 gives f^(k)(0) = 0 for all k >= 2. f is analytic on (-1,infinity) (simple Perron eigenvalue), so f(om) = om/R there. But the tilted generator at rho_a = 1, rho_b = 0 has the form W_0 + zB, where B collects the exits to b; B lowers the particle number, so it is nilpotent, and the
largest eigenvalue of W_0 + zB is o(z) as z -> infinity. Contradiction; so f''(0) < 0. Then the concave function f lies strictly below its tangent at 0 away from 0: f(om) < om/R for om != 0. Finally Var = mu''(0) = f'(0) om''(0) + f''(0) om'(0)^2 = J coth(A/2) + f''(0) Delta^2. QED

**Corollary (partial exclusion). PROVED.** At most k particles per site, rates c_xy eta_x(k-eta_y), Gr_x rho_r(k-eta_x), Gr_x(1-rho_r)eta_x: take k copies of every site, join all copies of x to all copies of y with conductance c_xy, and lump. Theorem 6 applies, with R of the enlarged graph.

**Theorem 7 (variance identity). PROVED.** Sums run over all edges e = xy, reservoir edges included, grad_e = phi_x - phi_y. For kappa = -1, +1
   **Var - J coth(A/2) = 2 Delta^2 [ kappa q + sum_e c_e grad_e^2 g_e ]**,  q = (1/3)(1/R - sum_e c_e grad_e^4) > 0,  g >= 0,
where <eta_x eta_y> - rho_x rho_y = kappa Delta^2 g_xy for two sites, and g = 0 on reservoir edges. For kappa = 0 the left side is 0. Consequences for Delta != 0:
- **Inclusion: Var > J coth(A/2) on every finite connected graph, at all densities**: the first term is positive, the second is not negative (it is 0 for a single site).
- Exclusion: the two terms have opposite signs, since negative correlations raise the variance; the identity alone does not give the bound. With Theorem 6 (f''(0) < 0) it yields the inequality sum_e c_e grad_e^2 g_e < q on every graph.

Proof. Let Z' = sum_e grad_e Z_e, Z_e = net flow along e. By particle conservation Z' = Z - sum_x phi_x(eta_x(t)-eta_x(0)); the correction has bounded variance in the stationary state, so Z and Z' have the same variance rate.
Given eta, the mean flow rate along e is c_e(eta_x - eta_y) for all kappa (with eta_r = rho_r), and sum_e c_e grad_e(eta_x-eta_y) = Delta/R by harmonicity: it is not random. So Z' - Jt is a martingale, and
   Var = sum_e c_e grad_e^2 <eta_x(1+kappa eta_y) + eta_y(1+kappa eta_x)> = sum_e c_e grad_e^2 [rho_x + rho_y + 2 kappa rho_x rho_y + 2 kappa^2 Delta^2 g_e].
For any function psi, harmonicity gives sum_e c_e grad_e(psi(phi_x)-psi(phi_y)) = (psi(1)-psi(0))/R. psi = phi^2: sum c grad^2(phi_x+phi_y) = 1/R. psi = phi^3, with phi_x^2+phi_x phi_y+phi_y^2 = 3 phi_x phi_y + grad^2: sum c grad^2 phi_x phi_y = q.
With rho_x = rho_b + Delta phi_x: sum c grad^2(rho_x+rho_y) = (rho_a+rho_b)/R and sum c grad^2 rho_x rho_y = rho_a rho_b/R + Delta^2 q. This is the identity.
q > 0: |grad_e| <= 1, and a path that carries current has at least two edges, whose drops add up to 1.
*Sign of g.* Let M(x,y) = <eta_x eta_y> for x != y, and for kappa = 1 also M(x,x) = <eta_x(eta_x-1)>/2. A direct computation (duality [9]) gives dM/dt = L2 M, L2 = generator of two dual particles, absorbed at reservoir r with value rho_r, which jump independently except that for an adjacent pair the rate of one jumping onto the other
is c_xy(1+kappa). Two independent walkers annihilate rho_x rho_y. So C = M - rho rho satisfies -L2 C = kappa c_xy(rho_x-rho_y)^2 for x != y, zero on the diagonal, and C = 0 after absorption. The dual chain is finite and is absorbed with certainty, so C = kappa Delta^2 g, where g is its Green function applied to c_xy(phi_x-phi_y)^2 >= 0.
For kappa = 1 the same closed equation bounds second moments uniformly in time; birth rates are linear in the particle number, so there is no explosion, and a stationary state with finite second moments exists. (Positive correlations of the inclusion process are known [10].) QED

**Explicit cases.**
- Exclusion chain, L sites, Ga = 1/A1 at site 1, Gb = 1/B1 at site L, bulk rate 1: R = N := L-1+A1+B1, g_ij = (A1+i-1)(B1+L-j)/(N^2(N-1)) for i < j, and with G(x) = x(x-1)(2x-1), L >= 2,
  Var = (rho_a+rho_b-2rho_a rho_b)/N - Delta^2 [G(N)-G(A1)-G(B1)]/(3N^3(N-1)). This is the known formula [4], [1, eq. (9)]; Theorem 7 reproduces it (checked symbolically).
- Exclusion, two sites, all couplings 1, densities 1 and 0: q = 8/81, g_12 = 1/18, excess 2(-8/81 + 1/162) = -15/81.
- **Inclusion, one site:** Var - J coth(A/2) = 2 A1 B1 Delta^2/N^3, N = A1+B1. With unit couplings and densities r and 0: J = r/2, the bound is r/2, and Var = r/2 + r^2/4.

These inclusion examples show that some condition on the interaction is needed. [1] names repulsion as the origin of its bound; here the particles attract.

**Independent particles (standard).** mu(l) = [rho_a(e^l-1)+rho_b(e^-l-1)]/R = E(l).

**Ballistic fermions, reservoirs at equal temperature. PROVED from the known formula for the generating function [11].** (Variance: [1].) mu(l) = int (d eps/2 pi) ln(1 + T(eps) om_eps(l)), with om_eps as om above and the occupations n_a, n_b at energy eps in place of the densities. ln(1+x) <= x gives mu(l) <= int (d eps/2 pi) T om_eps = E(l) for all real l,
because at equal temperatures n_a(1-n_b)/(n_b(1-n_a)) = e^A for every energy. For free bosons at equal temperature the corresponding standard formula (quoted here without a source and not used elsewhere) has -ln(1 - T om) >= T om, and the inequality is reversed where mu is finite.

## 6. Checks. NUMERICAL (sim/check.py)
- Identity (*) and the chain variance: symbolic.
- Theorem 6: 60 random graphs with up to 5 sites, 4 values of l each: dependence on om only, to relative accuracy 1e-7; no violation of mu <= E.
- Theorem 7: exclusion on 60 random graphs with up to 5 sites, largest deviation 5e-6 (finite differences); the correlation term is at most 0.19 q there. The two-site case -15/81. Inclusion with one and two sites, occupation cut off at 60 and 24.
- mu_add on its monotone branch for four functions s obeying (R), one of them convex: no violation.

## 7. OPEN
1. mu_full <= E for all l under (R) without concavity.
2. Inclusion process: mu(l) >= E(l) for all l where mu is finite.
3. Other finite chains under a microscopic form of (R).
4. Systems with a bulk field or long-range forces, such as the charged-particle model of [1].

## References
- [1] Upper bounded current fluctuations in one-dimensional driven transport systems. Phys. Rev. E (2025), doi 10.1103/rzym-ll9r. arXiv 2412.14293.
- [2] Current fluctuations in nonequilibrium diffusive systems: an additivity principle. Phys. Rev. Lett. 92, 180601 (2004).
- [3] Non equilibrium current fluctuations in stochastic lattice gases. J. Stat. Phys. 123, 237 (2006).
- [4] Current fluctuations in the one-dimensional symmetric exclusion process with open boundaries. J. Stat. Phys. 115, 717 (2004).
- [5] Exact current statistics of the open symmetric exclusion process at finite size from an inhomogeneous T-Q relation. Preprint (2026), Zenodo 25262404.
- [6] Negative dependence and the geometry of polynomials. J. Amer. Math. Soc. 22, 521 (2009).
- [7] Distributional limits for the symmetric exclusion process. Stochastic Process. Appl. 119, 1 (2009).
- [8] A limit theorem for particle current in the symmetric exclusion process. Electron. Commun. Probab. 15 (2010).
- [9] Duality and hidden symmetries in interacting particle systems. J. Stat. Phys. 135, 25 (2009).
- [10] Correlation inequalities for interacting particle systems with duality. J. Stat. Phys. (2010), doi 10.1007/s10955-010-0055-0.
- [11] Electron counting statistics and coherent states of electric current. J. Math. Phys. 37, 4845 (1996).
