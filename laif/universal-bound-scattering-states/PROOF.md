# Uniform bounds on scattering states for bounded potentials of bounded support

Numbers in square brackets refer to the list at the end.
Labels: PROVED (written proof here, using quoted standard theorems where named), COMPUTED (floating point, no part of a proof), OPEN.

**First of all.** The conjecture treated here is, for real potentials, a corollary of a published resolvent bound [2]; see Section 1. The compactness argument given below is also known: it was used in 1986/87 for resonance widths [3], [4]. What is added is quantitative: above all the high-energy limit (Section 2) and the low-energy powers with their thresholds (Section 5). The explicit bound for all energies (Theorem C) is included for completeness and is not claimed as new: [7] is about explicit lower bounds on resonance widths in three dimensions, we could not read its full text, and it may contain a comparable bound.

## 0. Question and setting

Source [1], p. 10:

> "Conjecture. Let V obey |V| <= V0, and V(x) = 0 when |x| >= R0, for some finite V0, R0. Then any scattering state psi of H = p^2/2M + V(x) obeys |psi| <= B_{V0,R0}, for a universal constant B_{V0,R0} which is independent of the details of V (but may depend on the incident momentum and mass)."
> "To our knowledge, this conjecture is neither proven nor refuted in three dimensions."

- Norm: sup over all of R^3. Scattering state: incident wave e^{ikx} plus outgoing wave (Sec. 2 there).
- "Universal" = the same for all V in the class; dependence on k and M is allowed.
- Real or complex: the statement of the conjecture does not specify this. Lemma 3 of [1], in the section before it, is stated for real-valued V. Both cases are treated here.

Units: 2M = 1 and R0 = 1 by scaling, so nu = 2M V0 R0^2, kappa = |k| R0. B = unit ball, ||.|| = L^2(B) norm unless stated.
C(nu) = {V real, measurable, |V| <= nu on B, V = 0 outside B}.
G = G_kappa has kernel e^{i kappa|x-y|}/(4 pi|x-y|). A scattering state solves

    psi = phi0 - G V psi,  phi0 = e^{i kappa theta.x},  |theta| = 1.                         (LS)

B(kappa,nu) = sup of |psi(x)| over V in C(nu), theta, x. B_rad: the same with V radial.

Notation: h_l = j_l + i y_l; phi0 = sum alpha_lm j_l(kappa r) Y_lm with sum_m |alpha_lm|^2 = 4 pi (2l+1); outside B,
psi - phi0 = sum c_lm h_l(kappa r) Y_lm with c_lm = -i kappa int_B j_l(kappa r) conj(Y_lm) V psi. Put S^2 = sum |c_lm|^2.

**Flux identity (V real).** 0 = Im int V|psi|^2 = Im int conj(phi0) V psi - Im int V psi conj(G V psi), and Im G has kernel
kappa sum j_l j_l Y_lm conj(Y_lm). Hence

    S^2 = - kappa Im int_B conj(phi0) V psi.                                                 (F)

If psi is replaced by a solution f of f = -G V f, the same computation gives S = 0.

## 1. Theorem A: the conjecture, real V. PROVED (all d >= 1)

**Known source of the result.** Theorem 1 of [2] bounds the cut-off resolvent of -h^2 Delta + V(.;h) - lambda^2 by C exp(C h^{-4/3} log(1/h)) for h <= h0, lambda in a compact interval away from 0, and real V(.;h) that may depend on h, with |V| <= C_V and support in a fixed ball. By contradiction, C and h0 are uniform over that class. Given (k,V0,R0), regard the support as lying in a larger ball of radius R'. After scaling, h = lambda/(kR'), while C_V = lambda^2 V0/k^2 stays fixed (2M = 1), so h <= h0 for R' large. The resolvent bound together with (LS) bounds psi first in L^2(B) and then in sup norm. So the conjecture for real V follows from [2]. The direct proof below is shorter; its method is that of [3], [4].

**Theorem A.** For V in C(nu), kappa > 0, (LS) has exactly one bounded solution, and B(kappa,nu) < infinity. The bound is uniform for kappa in compact subsets of (0,infinity), and the supremum is attained.

Proof.
1. *Compactness.* On C(closed B), g -> G g maps bounded sets of L^inf(B) to equicontinuous sets (weakly singular kernel). It maps weak-\* convergent sequences to uniformly convergent ones, also when kappa_n -> kappa.
2. *No outgoing solution.* Let V in C(nu), f bounded, f = -G V f. By (F) with S = 0 all c_lm vanish, so f = 0 outside B. Then f is in H^2_loc and |Delta f| <= (nu + kappa^2)|f|. Unique continuation gives f = 0. (Theorem used: if u is in H^2_loc(R^d), |Delta u| <= C|u| a.e. and u = 0 on an open set, then u = 0; Carleman for d = 2, Aronszajn 1957 for all d >= 2, bounded potentials. For d = 3 it also follows from (2.2) below, because then F(1) = 0.)
3. *Existence, uniqueness.* I + G V is Fredholm of index 0 on C(closed B) by 1 and injective by 2.
4. *Uniform bound.* Suppose V_n in C(nu), kappa_n -> kappa > 0, A_n = sup_B|psi_n| -> infinity. Put f_n = psi_n/A_n. Then f_n = phi0/A_n - G_n V_n f_n. By 1 a subsequence has f_n -> f uniformly on B, V_n -> V weak-\*, with V in C(nu) (the set is convex and weak-\* closed, and real). Then V_n f_n -> V f weak-\*, so f = -G V f with sup_B|f| = 1. This contradicts 2.
5. *Outside B:* |psi| <= 1 + (nu/2) sup_B|psi|, since int_B dy/(4 pi|x-y|) <= 1/2 for every x.
6. *Attained:* the same limit without normalisation shows that (V,theta) -> psi is continuous from weak-\* to uniform convergence on compact sets. |psi| tends to 1 at infinity, uniformly over the class, and B(kappa,nu) > 1 for nu > 0 (take V = -eps sgn cos(kappa(|x| + theta.x)) with small eps in the first Born term). So the maximum over x is attained too. QED

Other d: the kernel is still weakly singular and Im G is still a positive sum of products of regular radial functions, so steps 1 to 6 are unchanged (in d = 1 the second-order ODE replaces unique continuation).

**Corollary.** For fixed kappa the cross sections S^2/kappa^2 are bounded over C(nu). For each compact J in (0,infinity) there is delta > 0 such that no V in C(nu) has a resonance z with Re z in J, -delta < Im z < 0. (Otherwise z_n -> kappa in J and normalised f_n = -G_{z_n} V_n f_n converge as in step 4.) This is the "maximum lifetime" of the source.

**Credit.** For V >= 0 this statement on resonance widths is known: [4], Theorem II.1, shows by the same compactness method that the smallest width is attained and positive for V >= 0 with bounded support and bounded L^p norm, with resonance energies in a compact interval of (0,infinity); there the case p = infinity in two and three dimensions is attributed to [3]. For real V of any sign it follows from Theorem 3 of [2] by the scaling above.

## 1b. Complex V

**Theorem A'.** PROVED.
1. For every kappa > 0 the conjecture is false for complex V when nu is large: there is nu_c(kappa) < infinity such that no uniform bound exists for nu >= nu_c(kappa).
2. It is true for complex V if nu < 2 (then B <= 1/(1-nu/2)), or if kappa > 2 nu (Theorem B), or for all nu if Im V <= 0 (absorption).

Proof. 1. F(K) = K cos K - i kappa sin K is entire of order 1 and not of the form P(K)e^{cK}, so it has infinitely many zeros. Take K != 0 with F(K) = 0. K^2 != kappa^2, because F(+-kappa) = +-kappa e^{-+i kappa} != 0. Put D = K^2 - kappa^2, V_t = -(1-t) D on B. The s-wave part of psi in B is a multiple of j_0(K_t r), and matching at r = 1 gives |psi(0)| = 1/|cos K_t - i(kappa/K_t) sin K_t|, K_t^2 = kappa^2 + (1-t)D. The denominator is analytic in t, not identically zero (at t = 1 it is e^{-i kappa}), and vanishes at t = 0. So |psi(0)| -> infinity as t -> 0+, while |V_t| <= |D|.
(Only l = 0 contributes at x = 0.)
2. nu < 2: the norm of G V on L^inf is <= nu/2. Im V <= 0: for f = -G V f, sum|c_lm|^2 = kappa int Im V|f|^2 <= 0 replaces S = 0, and the set {Im V <= 0, |V| <= nu} is convex and weak-\* closed; the rest of proof A is unchanged. QED

COMPUTED: the smallest |D| found among complex s-wave square wells: kappa = 0.01: 2.4674; 0.5: 2.522; 1: 2.694; 3: 5.525; 10: 30.67. These are upper bounds for nu_c(kappa). The exact nu_c is OPEN.

## 2. Theorem B: high energy, sharp. PROVED (d = 3)

**Theorem B.** If kappa > 2 nu, then (V real or complex)

    B(kappa,nu) <= 1 + nu/2 + 2 nu^2/(sqrt(3)(kappa - 2 nu)).

For fixed nu, real V: lim B(kappa,nu) = 1 + nu/pi as kappa -> infinity. For complex V the limit is 1 + nu/2.

**Limit and supremum do not commute.** For one fixed V, sup|psi| -> 1 as kappa -> infinity (the first Born term tends to 0 uniformly by the Riemann-Lebesgue lemma, the rest is O(nu^2/kappa)). The supremum over the class at each kappa tends to 1 + nu/pi, because the worst potential changes with kappa.

Proof. *Step 1:* ||G|| <= 2/kappa on L^2(B). With U(t) = sin(t sqrt(-Delta))/sqrt(-Delta), chi = 1_B and the strong Huygens principle (chi U(t) chi = 0 for t > 2), chi G chi = int_0^2 e^{i kappa t} chi U(t) chi dt. Integrate by parts: chi U(t) chi is norm continuous, vanishes at t = 0 and t = 2, and has strong derivative chi cos(t sqrt(-Delta)) chi of norm <= 1.
*Step 2:* the Neumann series gives ||psi - phi0|| <= q/(1-q) ||phi0||, q = 2nu/kappa, ||phi0||^2 = 4 pi/3. Write psi = phi0 - G V phi0 - G V(psi - phi0). The second term is <= nu/2. The third is <= nu (4 pi)^{-1/2} (4 pi/3)^{1/2} q/(1-q), because int_B dx/(16 pi^2|x-y|^2) <= 1/(4 pi). (Both kernel integrals are largest at y = 0, by rearrangement, also for y outside B.)
*Step 3 (limit).* Up to O(nu^2/kappa) uniformly, |psi(y)| = |phi0 - G V phi0|(y). For real V, |G V phi0(y)| <= nu sup_gamma int_B |cos(kappa(|x-y| + theta.x) + gamma)| dx/(4 pi|x-y|). For y in B the function |x-y| + theta.x has zero gradient only on a null set (a half line), so by Fourier expansion of |cos| and the Riemann-Lebesgue lemma the integral tends to (2/pi) int_B dx/(4 pi|x-y|) <= 1/pi. The convergence is uniform in gamma and in y in compact sets (y_n -> y: use coordinates centred at y_n; the indicator functions converge in L^1). For |y| >= 2 the integral is trivially <= int_B dx/(4 pi|x-y|) <= 1/6 < 1/pi.
Equality in the limit: y = 0, V = -nu sgn cos(kappa(|x| + theta.x)); then Re(-G V phi0)(0) -> nu/pi. For complex V take V = -nu e^{-i kappa(|x|+theta.x)}. QED

## 3. Theorem C: explicit constant for all energies, real V. PROVED (d = 3)

**Theorem C.** Let V be in C(nu).
- If nu < 2: B(kappa,nu) <= 1/(1 - nu/2).
- If nu >= 2: let N be the least integer >= max(nu^{2/3}, 4 kappa). Then

      B(kappa,nu) <= 44 N^{7/2} e^{3N/8} kappa^{-1} (eN/(2 kappa))^{N-1}.                    (C)

So ln B <= N ln(N/kappa) + O(N), with N ~ max((2M V0 R0^2)^{2/3}, 4 k R0). For kappa > 2 nu use Theorem B instead.

Proof. The first item is the Neumann series on L^inf. The constant is explicit but not sharp: at low energy its power of 1/kappa is N, far above the exact one in Theorem E.
Let nu >= 2, so N >= 2 (2^{2/3} > 1). Put a = nu^{2/3}/2; then a <= N/2, kappa <= N/4.

**3.1 Carleman identity.** v = r psi(r omega), Lambda = -Delta_{S^2}/r^2, inner products and norms |.| on L^2(S^2), phi' = a r^{1/3}, phi = (3/4) a r^{4/3}, w = e^phi v. Round brackets (f,g) denote the inner product of L^2(S^2). Then w'' = 2 phi' w' + (phi'' - phi'^2 + Lambda + V - kappa^2) w. Let

    F = |w'|^2 - ((Lambda - kappa^2 - phi'^2) w, w).

Then F' = 4 phi'|w'|^2 + 2 Re((phi''+V)w, w') + (2/r)(Lambda w, w) + 2 phi' phi''|w|^2, and

    (r^2 F)' = (2r + 4a r^{7/3})|w'|^2 + (2 kappa^2 r + (8/3) a^2 r^{5/3})|w|^2 + 2 r^2 Re((phi''+V)w, w').

The Lambda terms cancel. The identity holds for psi in C^inf(closed B) with V psi replaced by Delta psi + kappa^2 psi, and extends to H^2(B) by density: a function in H^2(B) has a trace in H^{3/2} and a normal derivative in H^{1/2} on the unit sphere, so F(1) is defined and continuous on H^2(B) for V in L^inf only. For smooth psi, r^2 F -> 0 as r -> 0, so there is no boundary term at 0.
Cross terms: 2r^2 phi''|w||w'| = (2a/3) r^{4/3}|w||w'| <= r|w'|^2 + (a^2/9) r^{5/3}|w|^2, and 2 r^2 nu|w||w'| <= 4a r^{7/3}|w'|^2 + (nu^2/(4a)) r^{5/3}|w|^2. With a = nu^{2/3}/2 the remaining coefficient of r^{5/3}|w|^2 is (23/9)a^2 - nu^2/(4a) = (5/36) nu^{4/3} >= 0.349 (as 2.519^3 < 16). So

    F(1) >= int_0^1 ( r|w'|^2 + 0.349 r^{5/3}|w|^2 ) dr.                                     (2.2)

**3.2 Weight at the origin.** Averaging |w(r)|^2 = |w(s)|^2 - int_r^s 2Re(w,w') over s in (1/2,1) and integrating over r < 1/2, with X = int_0^{1/2}|w|^2, Y = int_{1/2}^1|w|^2, W = int_0^1 r|w'|^2:
X <= Y + W + X/2 + Y/2, so int_0^1|w|^2 <= 4Y + 2W, and Y <= 2^{5/3} int r^{5/3}|w|^2. Since phi >= 0,

    Z^2 := ||psi||^2 <= int_0^1 |w|^2 dr <= 37 F(1).

**3.3 Hankel facts.** For l >= 0 at r = 1 write (r h_l(kappa r))'/(r h_l(kappa r)) = -E_l + iJ_l.
kappa^2 r^2|h_l(kappa r)|^2 = sum_{m=0}^l t_m, where t_m = (2l-m)!(2l-2m)!/(m!((l-m)!)^2) (2 kappa r)^{2m-2l}. Hence E_l is the mean of l - m under the weights t_m, so 0 <= E_l <= l. Moreover t_{m+1}/t_m <= lambda/(m+1), lambda = 2 kappa^2/(l+1), so the law of m is dominated by a Poisson(lambda) law and

    l - 2 kappa^2/(l+1) <= E_l <= l.

The Wronskian gives J_l = 1/(kappa|h_l(kappa)|^2) <= kappa (the term m = l equals 1). From h_l as a finite sum and (l+i)(l+1-i) <= l(l+1):
kappa|h_l(kappa)| <= sum_{m<=l} (l(l+1)/(2 kappa))^m/m! <= (e max(1,(l+1)/(2 kappa)))^l.
Consequently |h_l(kappa)| <= H := kappa^{-1}(eN/(2 kappa))^{N-1} for l <= N-1.
Derivative: with D(r) = Re of the logarithmic derivative, rD(r) = -mean(l-m) is non-decreasing in r, so D' >= -D/r = E_l > 0 at r = 1. The real part of the Riccati equation is D' + D^2 - J^2 = l(l+1) - kappa^2.

**3.4 Boundary form.** v and v' are continuous across r = 1. So e^{-2 phi(1)}F(1) = sum_lm Q_l(v_lm), with Q_l(v) = |v'+av|^2 - (l(l+1) - kappa^2 - a^2)|v|^2, and v_lm = p + o, p = alpha_lm r j_l(kappa r), o = c_lm r h_l(kappa r).

*(i) l >= N.* Then l >= 4 kappa, 2a, 1. By the Riccati equation
Q_l(o)/|o|^2 = 2J^2 - D' + 2aD + 2a^2 <= 2J^2 + 2a^2 - (1+2a)E_l.
Here E_l >= 7l/8, and J = kappa/(kappa|h_l|)^2 <= 1/64, because kappa|h_l| >= (2l-1)!!/kappa^l >= (2l-1)!! 4^l/l^l, which is 4 at l = 1 and grows by factors > 2.9, while kappa <= l/4. Since 2a^2 <= a l, Q_l(o) <= -(3/4) l(1+a)|o|^2.
Cross terms: 0 <= p'/p <= l+1 and |o'| <= (l+1)|o|, l+1+a <= 5l/2, |l(l+1) - kappa^2 - a^2| <= 2l^2, so they are at most 16.5 l^2|p||o| <= (3/4) l|o|^2 + 91 l^3|p|^2. Also Q_l(p) <= 7.25 l^2|p|^2. Total Q_l(v) <= 100 l^3|p|^2.
With |j_l(kappa)| <= kappa^l/(2l+1)!! and kappa <= l/4, the sum over l >= 1 and m is at most sum 4 pi(2l+1) 100 l^3 (l/4)^{2l}/((2l+1)!!)^2 < 50: the terms for l = 1, 2 are 25 pi/3 < 26.2 and 40 pi/9 < 14, and for l >= 2 the ratio of successive terms is at most e^2 (l+1)^5/(16 l^3 (2l+1)(2l+3)), which decreases in l and is < 0.41 at l = 2, so the sum is < 26.2 + 14/0.59 < 50.

*(ii) l <= N-1.* Q_l(v) <= 2|v'|^2 + (3a^2 + kappa^2)|v|^2. With |o'|^2 <= (l^2+kappa^2)|o|^2, |p'| <= (1+kappa)|alpha|, |p| <= |alpha|:
Q_l(v) <= 6 N^2 H^2|c_lm|^2 + 8 N^2|alpha_lm|^2, and sum_{l<N}|alpha_lm|^2 = 4 pi N^2.

Together with 3.2 and phi(1) = 3a/4:

    Z <= sqrt(37) e^{3a/4} (6 N^2 H^2 S^2 + 32 pi N^4 + 50)^{1/2} <= e^{3a/4}(15 N H S + 105 N^2).   (3.1)

**3.5 Bound on S.** Split phi0 in (F) at l = 2N. The part l < 2N contributes at most sum|alpha||c| <= sqrt(4 pi) 2N S. The rest T satisfies ||T|| <= 3.6 kappa^{2N}/(4N+1)!! <= (3.6/(4N+1)) (e kappa/(4N))^{2N}, using (2n-1)!! >= (2n/e)^n. It contributes at most kappa nu Z||T||. Insert (3.1), nu <= N^{3/2}, e^{3a/4} <= e^{3N/8}, kappa H = (eN/2kappa)^{N-1}, and (eN/2kappa)(e kappa/4N) = e^2/8, e kappa/(4N) <= e/16:
N^{3/2} e^{3N/8} (e^2/8)^{N-1}(e/16)^{N+1} <= 0.0425 for all N >= 1, since the left side is e^{3/8}e^2/256 < 0.0425 at N = 1 and successive ratios are (1+1/N)^{3/2} e^{27/8}/128 < 1. The part of kappa nu Z||T|| from the term 105 N^2 in (3.1) is decreasing in N and below 1 at N = 2. Hence S^2 <= 7.1 N S + 0.6 S + 1 <= 7.4 N S + 1 (N >= 2), so S <= 8N.

**3.6 End.** For N >= 2, H >= (4/N)(2e)^{N-1} >= 10, so (3.1) gives Z <= 150 N^2 e^{3a/4} H. By (LS), |psi(x)| <= 1 + nu (4 pi)^{-1/2} Z <= 1 + 43 N^{7/2} e^{3N/8} H, which is at most (C). QED

**Remark.** The Carleman weight r^{4/3} with a ~ nu^{2/3} is the known one ([2], [5]). What is added is the exact outgoing boundary condition at |x| = R0, which gives explicit constants for every kappa > 0, including kappa -> 0, with no smallness condition on a semiclassical parameter.

## 4. Lower bounds and the radial class

Let z_l be the first positive zero of j_{l-1} for l >= 1, z_0 = pi/2. Thus z_1 = pi, z_2 is the smallest positive root of tan x = x, and z_l increases with l. (Computed: z_2^2 = 20.19, z_3^2 = 33.22.) For l >= 2, z_l^2 <= (2l+1)(2l+5)/2 <= pi^2 l^2, by the trial function r^{l-1}(1-r^2) for the first Dirichlet eigenvalue of B in the sector l-1; so z_l <= pi l for all l >= 1.

**Theorem D1.** PROVED. Let l >= 1, nu >= z_l^2, 0 < kappa <= 1. Then

    B(kappa,nu) >= B_rad(kappa,nu) >= |y_l(kappa)| >= (2l-1)!!/kappa^{l+1}.

If nu >= pi^2/4 (l = 0): B >= pi/(2 kappa).

Proof. For 0 < x <= 1: y_0 < 0 and (x^{l+1}y_l)' = x^{l+1}y_{l-1}, so all y_l < 0 and |x^{l+1}y_l| increases from (2l-1)!!. From the recurrences x y_l'/y_l = -(l+1) + x y_{l-1}/y_l = l - x y_{l+1}/y_l, and all ratios are positive, so this lies in (-(l+1), l). On (0,z_l) the function K j_l'(K)/j_l(K) decreases continuously from l to -(l+1). So there is K in (0,z_l) with K j_l'(K)/j_l(K) = kappa y_l'(kappa)/y_l(kappa). The well V = kappa^2 - K^2 on B has -nu <= V <= kappa^2 <= nu. The partial wave psi_l equals A j_l(Kr) in B, with |A| = 1/(kappa|K j_l'(K)h_l(kappa) - kappa j_l(K)h_l'(kappa)|). The y-terms cancel, and the Wronskian gives |A| = |y_l(kappa)/j_l(K)|, so |psi_l(1)| = |y_l(kappa)|. Finally psi_l is, up to a phase, the mean of psi against P_l(theta.omega), so |psi_l(r)| <= sup|psi|.
l = 0: take K = pi/2, V = kappa^2 - pi^2/4; then |psi(0)| = K/kappa. QED

**Theorem D2 (radial V).** PROVED. Let s = sqrt(nu + kappa^2) >= 1. Then

    B_rad <= (1 + nu/2) [ sqrt(3)(s+1)^2 s e^{3s/2} kappa^{-1} (e(s+1)/kappa)^s + (4 kappa+2)^2 + 1 ].

With D1 in the form |y_l(kappa)| (z_l <= pi l): for kappa <= 1 and nu >= pi^2, ln B_rad is comparable to sqrt(nu) ln(2 + sqrt(nu)/kappa), with absolute constants. In the semiclassical range (fixed energy, h -> 0) a bound exp(C/h) for radial bounded potentials of compact support is known [6]; what is stated here is the form for all kappa > 0.

Proof. Let y be the real regular solution of y'' = P y, P = l(l+1)/r^2 + V - kappa^2. For r >= 1, y = beta' h + conj, |beta'| = |beta|, h = r h_l(kappa r), and |r psi_l| = |y|/(2|beta|).
*l(l+1) <= s^2.* For r < r1 = sqrt(l(l+1))/s one has P >= 0, so y (normalised > 0 near 0) is convex with y(0) = 0 and y/r increases. So |psi_l| has its maximum over [0,1] at some r* >= r1. On [r1,1], 0 <= P + s^2 <= 3s^2, so q = y'^2 + s^2y^2 satisfies |q'| <= 3s q. At r = 1, |y| <= 2|beta||h_l| and |y'| <= 2|beta||h_l|(l^2+kappa^2)^{1/2}, so q(1) <= 12 s^2|beta|^2|h_l(kappa)|^2. For l >= 1: |psi_l(r*)| <= sqrt(q(r*))/(2|beta| s r*) <= sqrt(3) s e^{3s/2}|h_l(kappa)|, using 1/r* <= s/sqrt(2). For l = 0 use |y/r| <= sup|y'|. The Hankel bound of 3.3 and sum_{l<=s}(2l+1) <= (s+1)^2 give the first term.
*l(l+1) > s^2.* P >= 0 on (0,1], so y/r increases and y'(1)/y(1) >= 1. The Wronskian gives |beta| = (kappa/2)|y(1)||h||(-E_l + iJ_l) - y'/y| >= (kappa/2) y(1)|h_l(kappa)|, so |psi_l| <= 1/(kappa|h_l(kappa)|) <= min(1, kappa^l/(2l-1)!!). Terms with l <= 4 kappa + 1 give at most (4 kappa+2)^2, the others (then l >= 2, kappa <= l/4) less than 1 in total.
Outside B use step 5 of Theorem A. QED

**Theorem D3 (intermediate energies).** PROVED. If kappa > pi and nu <= kappa^2/2, then, already for radial V,

    B(kappa,nu) >= exp( (nu/(3 pi kappa)) (1 - pi/kappa) ).

In the original units the exponent is about 2M V0 R0/(3 pi k). So Theorem B (kappa > 2 nu) covers, up to a constant, exactly the range of nu/kappa where B is not exponentially large.

Proof. Let y'' = (V - kappa^2)y on (0,1), y(0) = 0, y'(0) = 1, with the feedback choice V = -nu sgn(y y'). In polar form y = sqrt(e) sin(t)/kappa, y' = sqrt(e) cos(t) this reads t' = kappa - (V/kappa) sin^2 t and e'/e = (V/kappa) sin 2t = -(nu/kappa)|sin 2t|. As nu <= kappa^2/2, kappa/2 <= t' <= 3kappa/2; V as a function of t is piecewise constant, so the solution exists and V is a bounded radial step potential. Hence int_0^1|sin 2t| dr >= (2/(3 kappa)) (2 t(1)/pi - 1) >= (2/(3 kappa))(kappa/pi - 1), so e(0)/e(1) >= exp((2 nu/(3 kappa^2))(kappa/pi - 1)). For r >= 1, y = 2 Re(beta' e^{i kappa r}/(i kappa)), so e(1) = 4|beta|^2, and |psi(0)| = |psi_0(0)| = y'(0)/(2|beta|) = (e(0)/e(1))^{1/2}. QED

**Consequence for general real V.** for kappa <= 1, D1 gives ln B >= c sqrt(nu) ln(2 + sqrt(nu)/kappa), while (C) gives the power nu^{2/3}. For kappa <= nu <= kappa^2/2 the exponents are nu/kappa below and N ln N, N ~ max(nu^{2/3}, kappa), above. OPEN: the correct power. The authors of [2] do not expect 2/3 to be optimal for real V and connect the question with Landis' conjecture. The factor ln(1/kappa) in the exponent is necessary: B >= (2l-1)!! kappa^{-l-1} with l ~ sqrt(nu)/pi.

## 5. Theorem E: the exact low-energy power

**Definition.** L(nu) = largest l such that some V in C(nu) has a solution f != 0 of f = -G_0 V f whose first non-zero exterior multipole has degree l (f ~ r^{-l-1}). L = -infinity if there is none. L_rad the same with V radial.

**Theorem E.** PROVED. "Comparable" and C(nu) refer to constants that depend on nu, are not explicit, and cannot be uniform in nu: those in item 3 blow up as nu increases to pi^2/4 and to pi^2.
Let x_0 be the smallest positive root of tan x = tanh x and mu_0 = x_0^2 (the first clamped-plate eigenvalue of B; computed: 15.418). Then pi < x_0 < 5 pi/4 < z_2.

1. B(kappa,nu) <= C(nu) kappa^{-(L(nu)+1)} for 0 < kappa <= 1. If L = -infinity, B is bounded as kappa -> 0.
2. For nu >= pi^2/4: L_rad(nu) = max{l : z_l^2 <= nu}, and B_rad(kappa,nu) is comparable to kappa^{-(L_rad+1)} for 0 < kappa <= 1. For nu < pi^2/4, L_rad = -infinity.
3. For the full class C(nu):
   - nu < pi^2/4: B is bounded as kappa -> 0;
   - pi^2/4 <= nu < pi^2: B is comparable to 1/kappa;
   - pi^2 <= nu < mu_0: B is comparable to 1/kappa^2.
4. In general L_rad(nu) <= L(nu) <= 0.461 nu^{2/3}.

Proof. *1.* First, L < infinity: if V_n, f_n (sup norm 1 on B) had first multipoles l_n -> infinity, a limit f != 0 solves f = -G_0Vf with no exterior multipole, so f = 0 outside B and f = 0 by unique continuation. The same argument shows each f has a first multipole.
Suppose A_n kappa_n^{L+1} -> infinity, A_n = sup_B|psi_n|, kappa_n -> 0. As in Theorem A, f_n = psi_n/A_n -> f, f = -G_0 V f, f != 0. (If L = -infinity this is already a contradiction.) Let l <= L be its first multipole. With c_n the coefficients of f_n and S_n^2 = sum|c_n|^2:
|c_{n,lm}| = kappa_n|int j_l(kappa_n r) conj(Y_lm) V_n f_n| >= c kappa_n^{l+1} for some m and large n, so S_n >= c kappa_n^{l+1}.
(F) divided by A_n^2 reads S_n^2 = -(kappa_n/A_n) Im int conj(phi0) V_n f_n. The part of phi0 of degree <= l contributes at most C S_n/A_n; the rest is O(kappa_n^{l+1}) in B and contributes at most C kappa_n^{l+2}/A_n. So A_n <= C/S_n + C kappa_n^{l+2}/S_n^2 <= C' kappa_n^{-(l+1)}, a contradiction.
*2 and 3, upper part.* Let h = V f, f = -G_0 h with first multipole l; ||h|| <= nu||f||. In sector l' >= l the norm of G_0 on L^2(B) is 1/z_{l'}^2 (eigenfunctions j_{l'}(xr) with x j_{l'}' + (l'+1) j_{l'} = x j_{l'-1} = 0; for l' = 0, cos x = 0). In sectors l' < l the exterior part vanishes, so f_{l'} is in H^2_0(B) and ||f_{l'}|| <= mu_{l'}^{-1}||Delta f_{l'}||, mu_{l'}^2 the lowest clamped eigenvalue of Delta^2 in that sector. For l' = 0, f = g/r with g proportional to sin xr/sin x - sinh xr/sinh x and g'(1) = 0, i.e. tan x = tanh x: this is mu_0. On (0,pi/2) tan x > x > tanh x, on (pi/2,pi] tan x <= 0, and tan reaches 1 > tanh at 5 pi/4, so pi < x_0 < 5 pi/4; and tan(5 pi/4) = 1 < 5 pi/4 gives z_2 > 5 pi/4. For l' >= 1, mu_{l'}^2 >= (buckling value) x (Dirichlet value) = z_{l'+2}^2 z_{l'+1}^2, so mu_{l'} >= z_2 z_3 > z_2^2 > mu_0. Hence nu >= min(z_l^2, mu_0,...,mu_{l-1}). This gives L = -infinity, L <= 0, L <= 1 in the three ranges of item 3.
For radial V each sector component of f solves the equation separately; the component with the first multipole l gives nu >= z_l^2. The set of radial V is weak-\* closed, so proof 1 applies in that class with L_rad.
*Lower parts:* D1. In particular its tuned wells converge, as kappa -> 0, to wells with a zero-energy state of order l, so L_rad >= l when z_l^2 <= nu.
*Blow-up of the constants.* If B <= C/kappa held with one C for all nu < pi^2 near pi^2 and kappa <= 1, continuity of B in nu at fixed kappa (scale V and use Theorem A, step 6) would give it at pi^2, against D1 with l = 1. The threshold pi^2/4 is the same with l = 0.
*4.* Use 3.1 with kappa = 0 and a slightly above (9/92)^{1/3} nu^{2/3} < 0.461 nu^{2/3} (the coefficient (23/9)a^2 - nu^2/(4a) is then positive); then F(1) > 0. If the first multipole l were >= a, the exterior solution c r^{-l'} would give Q_{l'} = (a-l')^2 - l'(l'+1) + a^2 = 2a^2 - 2al' - l' <= -l' < 0 for all l' >= l, a contradiction. QED

OPEN: is L(nu) = L_rad(nu) for all nu, i.e. can a non-radial potential have a zero-energy state of higher order at smaller strength? Is the power L(nu)+1 attained for the full class when nu >= mu_0?

## 6. Other dimensions and other classes

- **All d >= 1, bounded, compact support:** Theorem A. PROVED.
- **High energy, dimension 3 is critical.** d = 1, 2: the kernel integral over B is O(kappa^{-1}), O(kappa^{-1/2}), so by the Neumann series B -> 1. PROVED. d = 3: limit 1 + nu/pi (Theorem B). d >= 4: |G| ~ kappa^{(d-3)/2}|x-y|^{-(d-1)/2} away from the diagonal, so the first Born term reaches c nu kappa^{(d-3)/2}. That B itself grows at this rate needs a bound on the second Born term: OPEN.
- **V real in L^p, support in B, L^p norm <= V0, d >= 3.** p > d/2: a uniform bound holds (for V >= 0 and resonance widths this class is treated in [4]). PROVED: G maps L^p to C^alpha compactly, balls of L^p are weakly (p = infinity: weak-\*) compact, V_n f_n -> V f weakly, and unique continuation holds for V in L^{d/2} (a 1985 theorem, u in H^{2,q}_loc, 1/q = 1/2 + 1/d). The rest is as in Theorem A.
- **p <= 3/2 fails for every V0 > 0, d = 3.** PROVED, see Section 6.1. So p > d/2 is the sharp Lebesgue condition for d = 3.
- **Not compactly supported, d = 3:** |V(x)| <= V0 (1+|x|)^{-delta}, delta > 2, V real, V0, delta fixed: a uniform bound holds. PROVED: tails of int |V|/|x-y| are uniformly small, so the compactness steps hold on R^3. The limit f = -G V f is O(1/r), its far field vanishes by the flux identity, and since V f = O(r^{-delta-1}) is integrable with a power to spare, f and its derivatives are O(r^{-1-eta}). Kato's 1959 theorem (no such solution of -Delta f + V f = kappa^2 f, V = o(1/r), kappa > 0, unless f vanishes near infinity) and unique continuation give f = 0.
- **|V| <= V0 without control of the support: fails** for every V0 > 0, k > 0. PROVED: Theorem D3 with R0 -> infinity.

### 6.1 The borderline p = 3/2 in three dimensions

**Proposition.** For every kappa > 0 and eta > 0 there are bounded real radial V_n supported in B with L^{3/2} norm <= eta (hence L^p norm <= (4 pi/3)^{1/p - 2/3} eta for 1 <= p <= 3/2) and |psi_n(0)| -> infinity.

Proof. Put s = ln(1/r) and j(r) = sin(kappa r)/(kappa r). Let S0 >= 1 with kappa e^{-S0} <= 1, and S1 > S0 + 1. Choose a smooth function chi(s) with 0 <= chi <= 1, |chi'| <= 2, chi = 0 for s <= S0, chi = 1 for S0+1 <= s <= S1, chi = 0 for s >= S1+1. Let g(r) = exp(int_0^s chi(t)/t dt) and f = j g. Then g is constant near r = 0, and f = j for r >= e^{-S0}. Define

    V = (Delta f + kappa^2 f)/f = (Delta g)/g + 2 (j'/j)(g'/g).

V is real, bounded, radial, and zero for r >= e^{-S0}. So f is the s-wave part of psi: it is regular, solves the equation, and equals j_0(kappa r) outside the support (its outgoing coefficient is zero). By uniqueness and averaging over angles,
|psi(0)| = f(0) >= exp(int_{S0+1}^{S1} dt/t) = S1/(S0+1), which tends to infinity with S1.
Norm: with q = chi/s, Delta g/g = r^{-2}(q' + q^2 - q), and |q'| <= 3/s, q^2 <= 1/s, q <= 1/s. For kappa r <= 1, |j'/j| <= kappa^2 r/2, so the last term of V is at most kappa^2 q <= r^{-2}/s. So |V| <= 6/(r^2 s) for s >= S0, and

    int |V|^{3/2} dx <= 4 pi 6^{3/2} int_{S0}^infinity s^{-3/2} ds = 8 pi 6^{3/2} S0^{-1/2},

uniformly in S1. Choose S0 large, then S1 -> infinity. The bound for p < 3/2 is Hoelder's inequality. QED

## References

- [1] Stable minimum principles for scattering states. J. Phys. A 59, 375202 (2026). arXiv 2605.17139.
- [2] Semiclassical resolvent estimates for bounded potentials. Pure Appl. Anal. 1, 1 (2019). arXiv 1803.02450.
- [3] Potentials producing maximally sharp resonances. Trans. Amer. Math. Soc. 293, 723 (1986).
- [4] Maximally resonant potentials subject to p-norm constraints. Pacific J. Math. 129, 357 (1987).
- [5] Semiclassical resolvent bound for compactly supported L-infinity potentials. J. Spectr. Theory 10, 651 (2020), arXiv 1802.09008.
- [6] Semiclassical resolvent bounds for compactly supported radial potentials. J. Funct. Anal. 284, 109835 (2023), arXiv 2112.15133.
- [7] Lower bounds for resonance widths in potential and obstacle scattering. Commun. Math. Phys. 128, 263 (1990).
