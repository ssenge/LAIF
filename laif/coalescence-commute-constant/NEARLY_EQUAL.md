# Networks with nearly equal commute times, and random targets

This page uses the setting of Section 2 of the [main page](README.md): a finite irreducible reversible chain on V with n ≥ 2 states, stationary law π, conductances c(x,y), (Lh)(x) = Σ_y c(x,y)(h(x)-h(y)), commute times R(x,y) and T = t_com = max R. H_y is the hitting time of y. Let D(y) = E_πH_y and

&emsp;K = Σ_y π_yD(y) = ½Σ_(x,y) π_xπ_yR(x,y) ≤ ½(1-Σπ_x²)T.

This is Kemeny's constant, written τ_0 in [1], where the last inequality is also stated, and K_0 on the main page. It is the mean time from any state to an independent state with law π. No symmetry of the network and no condition on π are assumed. References are those of the main page.

## 1. Results

**Theorem N (nearly equal commute times).** Let C be the coalescence time of walks from all states, and κ = 1 - 2K/T, which lies in (0,1). Then

&emsp;EC ≤ (½ + 4κ^(1/3))T.

So for every sequence of networks in which the mean of R(x,y) for independent x and y with law π, divided by T, tends to 1, the upper limit of EC/T is at most ½. The theorem is a statement about limits: the bound is smaller than the bound 0.5858T of Theorem 9 on the main page only if κ < 10⁻⁵. As κ ≥ Σπ_x² ≥ 1/n, this needs n > 100000.

**Theorem S (random targets).** Let U_j be the set of j independent states with law π, and X an independent walk started with law π. The mean time until X hits U_j is at most K/j.

By Theorem S and the variational formula for hitting times, the first collision of k ≥ 2 independent walks started with law π has a mean time of at most K/(k(k-1)). This bound was proved in [1, Proposition 4.2] in another way, together with the fact that its constant is best possible for each fixed k; the argument from Theorem S is in Section 4.

## 2. Proof of Theorem N

We scale time so that T = 1 and use the form E(.,.), the products <x,y>, the kernel k(x,y) and the law μ of Sections 2 and 3 of the main page. Recall that 0 ≤ k ≤ 1, that Lk(.,y) = 2(δ_y-μ) with the unit mass δ_y, and that r = ½Σμ_xμ_yR(x,y) is the maximum of this form over all laws, with Σ_yR(x,y)μ_y ≤ 2r for all x. For a measure β ≤ π with mass q > 0 let g(x) = Σ_yk(x,y)β_y, so 0 ≤ g ≤ q. Let ν = β/q, and let a(β) be the mean of g/q under ν.

**Step 0.** a(β) ≤ min(1, κ/q²).

By definition k(x,y) = 2(<x,y> + ½ - r), and Σπ_xπ_y<x,y> = E(π-μ) = -K + Σ_(x,y)π_xR(x,y)μ_y - r ≤ r - K. So Σπ_xπ_yk(x,y) ≤ 1 - 2K = κ. As k ≥ 0 and β ≤ π, we get q²a(β) = Σβ_xβ_yk(x,y) ≤ κ. The bound 1 follows from g ≤ q.

**Step 1 (the potential).** Let f(u) = 1 + u/2 + u²/3 and I_s(β) = Σ_xβ_x·s·f(s·g(x)). For constants w, d ≥ 0 and s_0 > 0 let W(s) = w + d·1{s ≥ s_0} and

&emsp;H(β) = ∫_0^∞ W(s)[1 - e^(-I_s(β)) - sq·1{s<1}]ds/s², H(0) = 0.

This is concave in each coordinate β_x. It is enough that e^(-I_s) is convex in β_x, that is, (∂_xI_s)² ≥ ∂_x²I_s, and by scaling we may take s = 1. With g = g(x) and Z = Σ_yβ_yf'(g(y))k(x,y) ≥ g/2 we have ∂_xI = f(g) + Z ≥ 1 + g and

&emsp;∂_x²I = 2f'(g)k(x,x) + Σ_yβ_yf''(g(y))k(x,y)² ≤ 1 + (4/3)g + (2/3)g = 1 + 2g ≤ (1+g)².

**Step 2 (the drift).** Let A ≠ V be the set of holders of one opinion in the voter model, A ≠ ∅, and let β be π restricted to V\A. The proof of Lemma 3 of the main page uses of f and of the weight only that W ≥ 0, that f(0) = 1, that f is convex with f' ≥ ½, and that H is concave in each coordinate. Here H is continuous, also at 0, and can be differentiated under the integral, because I_s ≥ sq and the derivatives of I_s are polynomials in s. With the weight W it shows that the drift of H(β) is at most -μ(A)·J(β), where

&emsp;J(β) = ∫_0^∞ W(t/q)exp(-t·M f(tg/q))(1 + 2M f'(tg/q))dt

and M is the mean over the state with law ν. With a = a(β) we have 1 + 2M f'(tg/q) = 2 + (4/3)at. As (g/q)² ≤ g/q, also t·M f(tg/q) ≤ t + aP(t) with P(t) = t²/2 + t³/3. So

&emsp;J(β) ≥ ∫_0^∞ W(t/q)e^(-t-aP(t))(2 + (4/3)at)dt. (1)

**Step 3 (summation).** *If J(β) ≥ 1 for all β that occur, then EC ≤ w + d/s_0.*

Let F be the sum of H(β) over all opinions. An opinion without holders has μ(A) = 0 and keeps the constant value H(π). Before consensus no opinion is held by all states and the numbers μ(A) add up to 1, so the drift of F is at most -1. After consensus F = (n-1)H(π). At time 0 concavity gives F ≤ nH(π) - Σ_xπ_x∂_xH(π). So by Dynkin's formula EC ≤ H(π) - Σ_xπ_x∂_xH(π). Since Σ_xπ_x∂_xI_s(π) = s·dI_s(π)/ds, the terms with 1{s<1} cancel and the right side is ∫W(s)dX(s) with X(s) = (e^(-I_s(π))-1)/s. Here X(0+) = -1 and X(∞) = 0. With I = I_(s_0)(π) it is w + d(1-e^(-I))/s_0 ≤ w + d/s_0.

**Step 4 (choice of the constants).** Let first κ^(1/3) ≤ 0.167. Let d = 0.819, q_0 = 1.293κ^(1/3) < 1, s_0 = 0.4/q_0 and a_0 = κ/q_0², so a_0 < 0.5982κ^(1/3) < 1/10. Let w = 1/(2 - 6.134a_0). Then w ≥ ½, and w ≤ ½ + 2.213a_0, since w is convex in a_0 and this holds at a_0 = 0 and a_0 = 1/10.

- *q ≤ q_0.* If t ≥ 0.4, then t/q ≥ s_0, so W(t/q) ≥ w + d. As a ≤ 1, (1) gives J(β) ≥ w·r_1 + d·r_2 with r_1 = 2∫_0^∞e^(-t-P(t))dt > 1.1564 and r_2 = 2∫_0.4^∞e^(-t-P(t))dt > 0.5154. So J(β) ≥ 0.5782 + 0.4221 > 1.
- *q ≥ q_0.* By Step 0 a ≤ a_0. With e^(-aP) ≥ 1 - aP and ∫P(t)e^(-t)dt = 3, ∫tP(t)e^(-t)dt = 11, (1) gives J(β) ≥ w(2 + (4/3)a - 6a - (44/3)a²) ≥ w(2 - (14/3)a_0 - (44/3)a_0²) ≥ w(2 - 6.134a_0) = 1.

By Step 3 EC ≤ ½ + 2.213a_0 + 2.0475q_0 ≤ ½ + (1.324 + 2.648)κ^(1/3) < ½ + 4κ^(1/3).

For κ^(1/3) > 0.167 the bound of the theorem is larger than T, and EC < T by Theorem 1 of the main page. ∎

## 3. Proof of Theorem S

For U = V all quantities below are 0. For a nonempty set U ≠ V let G_U be the inverse of L restricted to V\U, extended by 0. Then v_U(x) = Σ_z G_U(x,z)π_z is the mean time from x to U, and h(U) = Σ_x π_xv_U(x) the mean time from π.

G_U is the covariance matrix of a centred Gaussian vector φ that is 0 on U. So h(U) is the variance of Σπ_xφ_x, and

&emsp;Σ_x π_xG_U(x,x) = h(U) + K_U with K_U = ½Σ_(x,y) π_xπ_yE(φ_x-φ_y)².

If U has one state, then E(φ_x-φ_y)² = R(x,y), so K_U = K. Adding a state to U means conditioning φ on the value 0 there, which does not increase any of these variances. So K_U ≤ K for every U.

Conditioning on φ_x = 0 for x not in U also gives h(U) - h(U+x) = v_U(x)²/G_U(x,x), and h(U+x) = h(U) for x in U. As Σπ_xv_U(x) = h(U), the Cauchy-Schwarz inequality yields

&emsp;Σ_x π_x[h(U) - h(U+x)] ≥ h(U)²/(h(U)+K).

So if x has the law π, the mean of h(U+x) is at most hK/(h+K) with h = h(U). This is an increasing concave function of h. By Jensen's inequality a_j = Eh(U_j) satisfies a_(j+1) ≤ a_jK/(a_j+K), that is, 1/a_(j+1) ≥ 1/a_j + 1/K. Since a_1 = ΣπD = K, we get a_j ≤ K/j. ∎

## 4. The first collision of k walks

Let τ_k be the first time at which two of k independent walks, all started with law π, are in the same state. We show Eτ_k ≤ K/(k(k-1)). The k independent walks form a reversible chain on V^k with the law π^k. Its Dirichlet form is 𝓔(f) = Σ_i 𝓔_i(f), where 𝓔_i(f) is the mean of the form e(g) = ½Σc(x,y)(g(x)-g(y))² of one walk, applied to the i-th coordinate, over the other k-1 coordinates with law π^(k-1).

Let A be the set of the vectors with two equal coordinates, u the mean hitting time of A, and m the mean of u under π^k. So m = Eτ_k, u = 0 on A, and m = 𝓔(u). Fix i and the other k-1 coordinates, and let U be the set of their values. As a function g of the i-th coordinate, u is 0 on U. For every function g with g = 0 on U we have (Σπ_xg(x))² ≤ h(U)e(g), because h(U) is the maximum of (Σπ_xg(x))²/e(g) over these functions with g ≠ 0. We take the mean over the other coordinates and use the Cauchy-Schwarz inequality:

&emsp;m² ≤ Eh(U_(k-1))·𝓔_i(u) for each i.

For at least one i we have 𝓔_i(u) ≤ m/k. So Eτ_k = m ≤ Eh(U_(k-1))/k ≤ K/(k(k-1)) by Theorem S, if m > 0. For m = 0 there is nothing to prove. ∎

## 5. Scope

The proofs are not formalized. The integrals r_1 and r_2 are bounded from below by lower sums in `sim/stationary.py`, computed in double precision; the margins of about 10⁻⁵ are far above the rounding errors. The program also tests Theorem S and the bound of Section 4 in exact fractions on random networks with up to 4 states; the proofs do not depend on these tests.
