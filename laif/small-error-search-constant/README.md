# The leading constant of small-error quantum search

2026-12-12

Search among N items with an unknown number k of marked items has to output a marked item with failure probability at most ε whenever k ≥ 1. Its quantum query complexity is Θ(√(N log(1/ε))) [1]. The best explicit algorithms use about 2.94√(N ln(1/ε)) queries [1, 2]. The lower bound of [1] has an unspecified constant; combined with the growth estimates of [7] for polynomials bounded at equally spaced points, the polynomial method [5] gives the constant 1/√2. This folder shows that the leading constant is exactly 1 with a phase oracle: every algorithm needs (1 − o(1))√(N ln(1/ε)) queries, with an explicit bound for every N, T and ε, and (1 + o(1))√(N ln(1/ε)) phase queries suffice for (ln N)² ≤ ln(1/ε) ≤ N/(8(ln N)⁴). The same constant holds for the standard bit oracle: every phase-oracle sequence of generalized amplitude-amplification iterates is matched, with the same failure probability on every input, by a standard-oracle algorithm with at most the same number of queries and one extra qubit (Theorem 6). The same Christoffel bound gives the ε-approximate degree of OR_N explicitly for every N and degree, up to a factor √N inside the exponent; its leading constant (1 + o(1))√(2N ln(1/ε)) also follows from [7]. For OR at small error the lower bound from approximate degree is therefore smaller by a factor √2 than the amplitude bound of Theorem 1, which is tight for phase oracles in the range of Theorem 2. Theorem 5 adds an explicit worst-case bound for minimum finding with failure ε: at most √(π/2)·√(N ln(1/ε))·(1 + o(1)) ≈ 1.2533·√(N ln(1/ε)) comparison queries as ε → 0 with ln(1/ε)/N → 0, from a descent by repeated fixed-point search followed by a zero-error search for the few remaining items, and every algorithm needs at least (1 − o(1))√(N ln(1/ε)) on some input in some run, the same leading term as for search.

## Setting

There are N items and an unknown input x ∈ {0,1}^N, with k = |x| marked items. An algorithm makes T queries and outputs an index i; it fails on x if x_i = 0. It must fail with probability at most ε on every input with k ≥ 1. On the input with k = 0 it fails with certainty. Two query models are used.

* Standard oracle: O|i, b⟩ = |i, b ⊕ x_i⟩, with any workspace.
* Phase oracle: O_β|i⟩ = e^{iβx_i}|i⟩, with the angle β chosen by the algorithm, and controlled versions allowed.

Q_ε(N) is the least T for which such an algorithm exists. Write L = ln(1/ε).

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Q_ε(N), lower bound, both models | Ω(√(N log(1/ε))) with an unspecified constant [1]; (1 − o(1))√(NL/2), implied by [5, 7] | **1/ε ≤ N(P_{T+2} − 1) < N e^{(T+2)²/(N−T−1)}** for every N, T ≤ N − 2, ε (Theorem 1), so Q_ε(N) ≥ (1 − o(1))√(NL) |
| Q_ε(N), phase oracle, upper bound | about 2.94√(NL) [1, 2] | **(1 + O(1/ln N))√(NL)** for (ln N)² ≤ L ≤ N/(8(ln N)⁴) (Theorem 2) |
| ε-approximate degree of OR_N | Θ(√(N log(1/ε))) [1]; (1 + o(1))√(2N log(1/ε)), implied by [5, 7], up to an absolute constant and a factor log N inside the exponent | **½ ln K_D ≤ ln(1/ε_D − 1) ≤ ½ ln(N K_D)** for the optimal error ε_D of degree D, so deg_ε(OR_N) = (1 + o(1))√(2N ln(1/ε)) (Theorem 4) |
| Q_ε(N), standard oracle, upper bound | about 2.94√(NL) [1, 2] | **(1 + O(1/ln N))√(NL)** in the same range (Theorems 2 and 6) |
| Minimum finding with failure ε, worst-case queries | O(√(NL)) in expectation [9]; O(√N·L) in the worst case by repeating [8]; O(√(NL)) in the worst case with unspecified constants, implied by [10, 11] | **at most 1.26·√(NL)(1 + o(1))** on every input and every run, as L → ∞ with L/N → 0; every algorithm needs at least (1 − o(1))√(NL) on some input in some run (Theorem 5) |
| Phase sequences e^{iα P}, e^{iβ Π} of two projectors given by controlled NOTs, calls per phase | 2 on each side [3] | **1 on each side**, for inputs in the range of P, prepared as the pair (V₊ψ ⊗ \|0⟩ + V₋ψ ⊗ \|1⟩)/√2 (Theorem 7) |

Here P_n = ∏_{i=1}^{n} (N + i)/(N + 1 − i). The bound 2.94 is the constant 2.45 of [1], stated there for log base 2, in units of ln.

**Theorem 1.** Let T ≤ N − 2. If a T-query algorithm, in either model, fails with probability at most ε on every input with k ≥ 1, then

  1/ε ≤ N K_{T+1} = N(P_{T+2} − 1) < N exp((T + 2)²/(N − T − 1)),

where K_d = Σ_{j=0}^{d} φ_j(0)² for the orthonormal polynomials φ_j of the uniform measure on {1, …, N}. Equivalently (T + 2)² > (N − T − 1)·ln(1/(Nε)). In particular, if L/ln N → ∞ and L/N → 0, then Q_ε(N) ≥ (1 − o(1))√(NL).

**Theorem 2.** There are N₀ and C such that for N ≥ N₀ and (ln N)² ≤ L ≤ N/(8(ln N)⁴) there is a phase-oracle algorithm with failure at most ε on every input with k ≥ 1 and at most √(NL)(1 + C/ln N) queries. By Theorem 6 the same bound holds for the standard oracle.

**Corollary 3.** In the range of Theorem 2, the phase-oracle query complexity is (1 + O(1/ln N))√(N ln(1/ε)). By Theorem 6 the same holds for the standard oracle.

**Theorem 4.** For 1 ≤ D ≤ N − 1 let ε_D be the least error max_x |p(x) − OR(x)| over real polynomials p of degree D on {0,1}^N. Then ε_D = 1/(1 + e^{G}), where G is the logarithm of max{q(0) : deg q ≤ D, |q(k)| ≤ 1 for k = 1, …, N}, and

  ½ ln K_D ≤ ln(1/ε_D − 1) ≤ ½ ln(N K_D).

With the bounds on K_D above, deg_ε(OR_N) = (1 + o(1))√(2N ln(1/ε)) when ln(1/ε)/ln N → ∞ and ln(1/ε)/N → 0. This leading constant also follows from the estimates of [7], which bound the growth of such q near the end of the grid up to an absolute constant and a factor log N; Theorem 4 adds the exact relation between ε_D and G and explicit bounds for every N and D.

A T-query algorithm that decides OR with two-sided error ε has acceptance probability of degree 2T, so Theorem 4 gives only T ≥ (1 − o(1))√(N ln(1/ε)/2). The argument of Theorem 1 applied to the rejection probability, a sum of squares of amplitudes of degree T, gives (1 − ε)/ε ≤ N K_T, so T ≥ (1 − o(1))√(N ln(1/ε)), and search followed by one verification query reaches this with a phase oracle in the range of Theorem 2.

The fixed-point search sequence of [4] also drives the failure to ε for every k ≥ 1, with order √N·ln(1/ε) queries, since it keeps the failure small for every real fraction of marked items. The bound √(N ln(1/ε)) uses that k is an integer: the extremal polynomials vanish on a block of small integers.

**Minimum finding.** There are N values T[1], …, T[N], ties allowed. As in [8], the algorithm chooses a reference index j classically for each query and applies O_j|i⟩ = (−1)^{[T[i] < T[j]]}|i⟩, controlled versions allowed. It must output an index of minimum value with probability at least 1 − ε on every input.

**Theorem 5.** As L → ∞ with L/N → 0, there is an algorithm that finds the minimum with failure probability at most ε and makes at most

  √(π/2)·√(NL)·(1 + o(1)),   √(π/2) ≈ 1.2533,

queries on every input and in every run; the factor 1 + o(1) is 1 + O(1/ln ln L) + O(√(L/N)) + O(ln N/√N). With two calls per phase in place of Theorem 6 the same algorithm makes at most √π·√(NL)·(1 + o(1)) ≈ 1.7725·√(NL) queries. Conversely, if L/ln N → ∞ and L/N → 0, every algorithm in this model makes at least (1 − o(1))√(NL) queries on some input in some run.

For the lower bound take inputs with values in {0, 1}. Let W be the set of indices of value 0, which is non-empty and otherwise unknown, and let f be its indicator. An index of minimum value is an index in W, so the algorithm solves search for W. A reference j outside W gives O_j|i⟩ = (−1)^{f(i)}|i⟩, the phase oracle of search, and a reference in W gives the identity. Simulate the algorithm with the search oracle alone: every call of every O_j, controlled or not, is answered by the same call of the search oracle, and the reference indices are recorded, at most T of them. Intermediate measurements are deferred and the run is padded to a fixed number of query slots, each controlled on the branch, so the simulation is a search algorithm with a fixed number of queries in either model of Theorem 1. On every classical history in which no reference so far lies in W, the unnormalized states of the algorithm and of the simulation are equal, by induction over the steps. Hence the first reference in W appears at each step with the same probability in both, and on the histories without such a reference the outputs have the same distribution. Since the algorithm outputs an index in W with probability at least 1 − ε, the recorded references together with the output contain an index in W with probability at least 1 − ε. A final search with failure ε over this list of at most T + 1 known indices costs O(√(TL) + 1) queries [1], or fewer than L queries by checking every entry when the list is shorter than L. This is a search algorithm with T + O(√(TL) + 1) queries and failure at most 2ε for every k ≥ 1, so Theorem 1 gives T + O(√(TL) + 1) ≥ (1 − o(1))√(NL). If T ≤ √(NL), then √(TL) ≤ √(NL)·(L/N)^{1/4} = o(√(NL)), which proves the lower bound; otherwise there is nothing to prove.

**Generalized amplitude amplification with the standard oracle.** Let P = |s⟩⟨s| and let Π project onto the marked indices. A phase-oracle algorithm of generalized amplitude-amplification iterates prepares ψ = e^{iα_m P}·O_{β_m} ⋯ e^{iα_1 P}·O_{β_1}|s⟩ with m phase queries, O_β = I + (e^{iβ} − 1)Π; the algorithm of Theorem 2 has this form, up to global phases.

**Theorem 6.** For every such ψ there is an algorithm with the standard oracle, one extra qubit and at most m standard queries whose failure probability equals ‖(I − Π)ψ‖² on every input. Each of its queries uses the extra qubit as target, between unitaries of the form (I − P) ⊗ I + P ⊗ K and unitaries on the extra qubit alone.

The matching is global, not query by query: the standard-oracle algorithm prepares the pair (ψ ⊗ |0⟩ + ψ̄ ⊗ |1⟩)/√2, where ψ̄ comes from the conjugate phases −α_j, −β_j and has the same failure probability.

**Two black-box projectors.** Let P and Π be projectors on a finite-dimensional Hilbert space H, available only through the controlled NOTs C_P NOT = P ⊗ X + (I − P) ⊗ I and C_Π NOT, or equivalently through controlled reflections, since a Hadamard gate on the target turns C_Π NOT into a controlled I − 2Π. For phases α_1, …, α_m and β_1, …, β_m put

  V_± = e^{±iα_m P} e^{±iβ_m Π} ⋯ e^{±iα_1 P} e^{±iβ_1 Π}.

**Theorem 7.** There are a unit vector a_0 ∈ C² and unitaries on one extra qubit, determined by the phases alone, such that a circuit with one extra qubit, at most m calls of C_Π NOT and at most m calls of C_P NOT maps ψ ⊗ a_0 to

  (V₊ψ ⊗ |0⟩ + V₋ψ ⊗ |1⟩)/√2

for every ψ in the range of P. Only this pair is prepared, not V₊ψ alone with the extra qubit restored. After a Hadamard gate on the extra qubit, its |0⟩ component is ½(V₊ + V₋)ψ.

The usual implementation of e^{iφ(2Π − I)} takes two calls of C_Π NOT around a rotation of the extra qubit [3], and the pair above, prepared with the extra qubit in state |+⟩, is the state used for real polynomials in [3]; Theorem 7 prepares it with one call per phase on each side. With e^{iφ(2Π − I)} = e^{−iφ}e^{2iφΠ} the two conventions differ by a relative phase between the two components, which a phase gate on the extra qubit removes. Circuits of this shape, projector-controlled reflections alternating with rotations of one extra qubit, are used in [13] for complex polynomials of block-encoded matrices; Theorem 7 shows that they reproduce every phase sequence of [3] exactly, in the pair form above. For P = |s⟩⟨s| and Π the marked indices, Theorem 7 contains Theorem 6, now with P also given as a black box; in particular every fixed-point sequence of generalized amplitude-amplification iterates with m phase pairs runs with m standard queries.

## Proof of Theorem 1

**Polynomial.** The final state is Σ_{i,w} α_{i,w}(x)|i, w⟩, where each α_{i,w} is a multilinear polynomial in x of degree at most T [5]. This holds for the phase oracle as well, since O_β = I + (e^{iβ} − 1)·diag(x). The failure probability is F(x) = Σ_{i,w} |(1 − x_i)α_{i,w}(x)|² = Σ_y |β_y(x)|², with β_y multilinear of degree at most T + 1.

**Symmetrization.** Let E_k be the average over the inputs with |x| = k. Then b_y(k) = E_k β_y is a polynomial in k of degree at most T + 1, and by the Cauchy-Schwarz inequality E_k F ≥ Σ_y |b_y(k)|². At k = 0 the only input is x = 0, and F(0) = 1, so Σ_y |b_y(0)|² = 1. For k ≥ 1, Σ_y |b_y(k)|² ≤ E_k F ≤ ε. With the unit vector u = (b_y(0))_y, the real polynomial r(k) = Re Σ_y ū_y b_y(k) has degree at most T + 1, r(0) = 1 and |r(k)| ≤ √ε for 1 ≤ k ≤ N.

**Christoffel bound.** Every real polynomial q of degree d ≤ N − 1 satisfies q(0)² ≤ K_d Σ_{k=1}^{N} q(k)², by the Cauchy-Schwarz inequality in the basis φ_j. Applied to r with d = T + 1, this gives 1 ≤ K_{T+1}·N·ε.

**Closed form.** The φ_j are discrete Chebyshev (Hahn) polynomials [6, Section 9.5]. Their norms and the Chu-Vandermonde sum at the point one step left of the grid give

  φ_j(0)² = (2j + 1)/N · ∏_{i=1}^{j} (N + i)/(N − i).

With g(n) = (N + n + 1)!(N − n − 1)!, g(n) − g(n − 1) = (2n + 1)(N + n)!(N − n − 1)!, so the sum telescopes to K_d = P_{d+1} − 1. Each factor of P_{d+1} is 1 + (2i − 1)/(N + 1 − i) ≤ exp((2i − 1)/(N − d)), and Σ_{i ≤ d+1} (2i − 1) = (d + 1)², so P_{d+1} ≤ exp((d + 1)²/(N − d)). ∎

The bound is tight up to the logarithmic term: K_d ≥ φ_d(0)² ≥ ((2d + 1)/N)·e^{d(d+1)/N}, and the extremal polynomial K_d(x, 0)/√K_d is bounded by 1 on the grid.

## Proof of Theorem 4

By symmetrization [5] it suffices to approximate the function that is 0 at k = 0 and 1 at k = 1, …, N by a univariate polynomial q of degree D. If q has error ε, then Q = (1 − q)/ε satisfies |Q(k)| ≤ 1 on the grid and Q(0) ≥ 1/ε − 1, so e^G ≥ 1/ε − 1. Conversely, if Q is extremal, then q = 1 − Q/(1 + e^G) has error 1/(1 + e^G), and q(|x|) is a polynomial of degree D on {0,1}^N. The two bounds on G are the Christoffel bound q(0)² ≤ K_D Σ_k q(k)² ≤ N K_D, and the kernel polynomial K_D(x, 0)/√K_D, which takes the value √K_D at 0 and is bounded by 1 on the grid, since |K_D(k, 0)|² ≤ K_D(k, k)·K_D and K_D(k, k) ≤ 1 at the points of the measure. ∎

## Proof of Theorem 2

**Realization.** With a phase oracle, the sequences that alternate phases e^{iφ(2|s⟩⟨s| − I)} about the uniform superposition |s⟩ with phase queries realize, by quantum singular value transformation [3, Theorems 3 and 17], the failure probability (1 − k/N)·b(k)² for every real polynomial b of degree m with b(0) = 1, all zeros real and positive, and (1 − x/N)·b(x)² ≤ 1 for all real x ∈ [0, N]. The construction uses m phase queries. The zero condition gives the complementary polynomial of the right parity.

**Equilibrium.** On the scale u = x/s, s = m²/N, the density ρ(v) = (2/π)·arcsin(min(1, √(1/(4v)))) solves a constrained equilibrium problem of the kind used in [7]: its logarithmic potential U(u) = ∫ ln|1 − u/v| ρ(v) dv is −1/2 for every u ≥ 1/4, and below 0 on (0, 1/4). It equals 1 on [0, 1/4], has the same total mass as the arcsine tail 1/(π√v), and U is computed in closed form from two classical integrals over [0, π/2].

**Construction.** Let s = D²/N, u* = (ln N)⁴, and assume s ≥ 8 and s·u* ≤ N/5. The zeros of T_D(1 − 2x/N) are c_i = (N/2)(1 − cos(π(i − 1/2)/D)), i = 1, …, D, with counting function C(x) = (D/π)·arccos(1 − 2x/N), and T_D(1 − 2x/N) = ∏_i (1 − x/c_i). Put n_C = round(C(s·u*)) and W = C⁻¹(n_C). Let η = ρ − ρ₀ with ρ₀(v) = 1/(π√v), E(u) = ∫₀^u η, F(x) = C(x) + s·E(x/s), and let g = min(1, F′) be the local density on [0, W], G(x) = ∫₀^x g, n = ⌊G(W)⌋. The local zeros are z_q = ⌈G⁻¹(q − 1/2)⌉, q = 1, …, n, and

  b(x) = ∏_{q ≤ n} (1 − x/z_q) · ∏_{i > n_C} (1 − x/c_i).

Then:
* g ≤ 1 and g = 1 on [0, s/4], so z_q = q for q ≤ A = ⌊s/4⌋. Consecutive half-integer quantiles of G are at least 1 apart, so the z_q are distinct positive integers.
* b(0) = 1, all zeros are positive, and the degree m = n + D − n_C is at most D, since G(W) ≤ F(W) = n_C + s·E(W/s) and E(W/s) < 0.
* Since C′(v) = ρ₀(v/s)(1 − v/N)^{−1/2}, the deficit δ = F′ − g is supported in [0, s/2], is at most 1, and has mass at most 0.07·s²/N.

**Potential.** Write f_x(v) = ln|1 − x/v|, so ln|b(x)| = Σ_z f_x(z), summed over the zeros of b. Let M = g·dv on [0, W] plus dC on [W, N]. The arcsine law has constant logarithmic potential on [0, N], so ∫ f_x dC = 0 for x ∈ [0, N]. Hence, with u = x/s,

  ∫ f_x dM = s·(U(u) − R(u)) − ∫ f_x δ,  R(u) = ∫_{W/s}^∞ ln|1 − u/v| η(v) dv.

Since |η(v)| ≤ 0.046·v^{−3/2} for v ≥ 1/4, |R(u)| ≤ C·u*^{−1/2}·ln(2 + u). Also −∫ f_x δ ≤ 0.07(s²/N)·ln N + 2, and U(u) ≤ −1/2 + C·s^{−3/2} for u ≥ A/s.

**Quadrature.** Let I_1 < … < I_r be consecutive intervals of length at least 1, each of mass 1 for a measure μ. Let p_j be a point of I_j extended to the right by at most 1/2. Assume:
* a cell with left end below 1/2 has sup I_j ≤ p_j ≤ x;
* near x (within distance 1) the density is at most 1, the cells are shorter than Λ, and ln(sup I_j/p_j) ≤ ln N.

Then Σ_j f_x(p_j) ≤ ∫ f_x dμ + C·ln N for x, Λ ≤ N. The reason is that f_x decreases on (0, x) and increases on (x, ∞), so far from x the cell errors are bounded by oscillations, which sum to at most twice the total variation. The at most four cells near x contribute O(ln N) each, since a mass-1 density bounded by 1 has ∫ ln|v − x| ≥ −ln 2 − 1.

**Values.**
* **x ∈ [A, N/2].** Apply the quadrature to the cells of G (points z_q) and to the Chebyshev cells beyond W (points c_i, density C′ < 1 on [W, 3N/4]). The leftover mass G(W) − n < 1 costs at most ln W + 2.
* **x ∈ (N/2, N].** Use ln|b(x)| ≤ Σ_q f_x(z_q) − Σ_{i ≤ n_C} f_x(c_i), which follows from |T_D| ≤ 1. Here f_x is smooth and decreasing on (0, W], and both sums are compared with their integrals in the same way.

In both cases ln|b(x)| ≤ −s/2 + Err with Err = C(s·u*^{−1/2}·ln N + (s²/N)·ln N + ln N). On [0, A] every factor of b is at most 1 in absolute value, because the block of integer zeros 1, …, A gives ∏_{q≤A} |1 − x/q| ≤ 1. Hence (1 − x/N)·b(x)² ≤ 1 on [0, N] once Err ≤ s/2, and the failure at every k ≥ 1 is at most e^{−s+2·Err}.

**Parameters.** With u* = (ln N)⁴ and s ≤ N/(5(ln N)⁴), Err ≤ C₁(s/ln N + ln N). Take s = (L + 2C₁ ln N)/(1 − 2C₁/ln N) and D = ⌈√(Ns)⌉. Since L ≥ (ln N)², s = L(1 + O(1/ln N)), the failure is at most ε, the realization above applies, and m ≤ D = √(NL)(1 + O(1/ln N)). The range of Theorem 2 is nonempty for N ≥ 6·10⁸, and N ≥ N₀ is needed as well. ∎

## Proof of Theorem 5

**Tools.** Exact search [12] for a assumed marked items among n finds a marked item with certainty when exactly a items are marked. With θ = arcsin√(a/n) it applies the oracle m = ⌈π/(4θ) − 1/2⌉ ≤ (π/4)√(n/a) + 1/2 times, the last time with a phase other than π. Such a phase costs two calls of O_j (one controlled call writes the bit [T[i] < T[j]] into a fresh qubit, a second one erases it), so a run costs at most m + 1 ≤ (π/4)√(n/a) + 3/2 queries. Find-all [11, Lemma 2]: if at most t items are marked, runs of exact search with assumed counts t, t − 1, …, 1, each excluding the items already found, find all of them with certainty, since the assumed count of each run bounds the number of items still unfound (a run whose assumed count equals the true count succeeds). One comparison T[a] < T[b] of two known indices costs one controlled call.

**Fixed-point search [4].** For w, δ ∈ (0, 1) there is a sequence of generalized amplitude-amplification iterates with l phase queries, 2l + 1 ≥ arccosh(δ^{−1/2})/arccosh((1 − w)^{−1/2}), which, started from the uniform state s, outputs a marked item with probability at least 1 − δ whenever the fraction of marked items is at least w. As w → 0 and δ → 0, l = (ln(4/δ)/4)·w^{−1/2}·(1 + o(1)). Its state stays in the span of the uniform states on the marked and on the unmarked items, so a marked output is uniform among the marked items. The bit [T[i] < T[j]] is written into a qubit by one controlled call of O_j, so Theorem 6 applies: the algorithm runs with l queries, and both halves ψ and ψ̄ of the pair lie in the same span, so the output distribution is the same.

**Algorithm.** Let r = ⌈L/(2π)⌉, β = e^{√L} and δ = 1/ln L (the correctness argument holds for any r, any ratios at most β and any failure δ_i per stage). Let K_m = r and K_{i−1} = βK_i, with m least such that rβ^m ≥ N, and put K_0 = N. Start with any reference y.

1. For the stages i = 1, …, m, repeat J_i times: run the fixed-point search over all N items for the items i′ with T[i′] < T[y] (reference j = y), with w = K_i/N and failure δ; compare its output with y and move y to the output if the output has smaller value.
2. Run find-all with t = r − 1 over all N items for the items below y, crossing out every output without checking it: a crossed-out unmarked item does not change the number of marked items still unfound, so the invariant of find-all holds. Return an index of minimum value among y and the outputs, by at most r − 1 comparisons.

The numbers J_i are fixed in advance, so the number of queries depends only on N and ε.

**Correctness.** Let c be the number of items with value below that of y; it never increases. If c < r after step 1, step 2 finds all of them with certainty and returns an index of minimum value. Consider stage i with c < K_{i−1} at its start, which holds for i = 1 since c ≤ N − 1. While c ≥ K_i, each repetition outputs an item below y with probability at least 1 − δ given the past, and then the output is uniform among the c items, so the new count is at most its rank among them minus one: uniform on {0, …, c − 1}, hence at most cU with U uniform on (0, 1). Coupling with independent trials and independent uniforms, the stage ends with c ≥ K_i only if a product of j independent uniforms is at least 1/β, where j is the number of successful repetitions. A sum of j independent exponentials is at most ln β with probability P(Poisson(ln β) ≥ j), so

  P(stage i ends with c ≥ K_i) ≤ p_i = Σ_j P(Bin(J_i, 1 − δ) = j)·P(Poisson(ln β) ≥ j).

Choose J_m with p_m ≤ ε/2 and J_{m−k} with p_{m−k} ≤ ε/2^{k+1}. Then step 1 leaves c ≥ r with probability less than ε, and the algorithm fails with probability less than ε.

**Queries.** For the last stage let s = ⌈5L/ln L⌉, u = ⌈(L + s ln 2 + ln 4)/(ln ln L − ln 2)⌉ and J_m = s + u. More than u failed repetitions have probability at most 2^{J_m}δ^u ≤ ε/4, and with at least s successes the Poisson term is at most (e√L/s)^s ≤ e^{−(5/2 − o(1))L} ≤ ε/4 for L large, so p_m ≤ ε/2. A repetition costs l_m + 1 queries with l_m = (ln(4 ln L)/4)·√(N/r)·(1 + o(1)), so the last stage costs J_m(l_m + 1) = (L/4)·√(N/r)·(1 + O(1/ln ln L)). Stage m − k needs J_{m−k} = O(L + k) repetitions at cost O(ln ln L·√(N/(rβ^k))) each, which sums over k ≥ 1 to O(L e^{−√L/2})·√(N/r). The comparisons of step 1 add O(L + √L ln N + ln² N/L). Step 2 costs at most Σ_{a<r}((π/4)√(N/a) + 3/2) + r ≤ (π/2)√(Nr) + O(L). With r = (L/(2π))(1 + O(1/L)), both main terms equal (√(2π)/4)·√(NL), and their sum is √(π/2)·√(NL). With two calls per phase the first term doubles, and r = ⌈L/π⌉ gives √π. ∎

For finite parameters `sim/descent.py` optimizes r, β, δ and every J_i and evaluates the exact worst-case count; `sim/descent_cert.py` checks the length of every fixed-point search and the failure bound p_i of every stage of these parameters in interval arithmetic:

| L | 20 | 50 | 100 | 400 | 1000 |
|---|---|---|---|---|---|
| Q/√(NL), N = 10¹⁰ | 2.88 | 2.42 | 2.20 | 1.94 | 1.81 |
| Q/√(NL), two calls per phase | 4.23 | 3.50 | 3.17 | 2.77 | 2.58 |

N = 10⁸ and N = 10¹² change these values by less than 0.005.

## Proof of Theorem 6

On an input with k marked items every state lies in the span of |u⟩ (uniform over the unmarked indices) and |t⟩ (uniform over the marked indices), tensored with the extra qubit, and |s⟩ = cos θ·|u⟩ + sin θ·|t⟩ with sin²θ = k/N; for k = 0 or k = N a formal |t⟩ or |u⟩ is added, and the identities below hold at every θ. With the extra qubit as target, one standard query is Π ⊗ X + (I − Π) ⊗ I. Conjugated by a unitary B on the extra qubit it becomes Q_R = (I − Π) ⊗ I + Π ⊗ R with R = BXB†, which covers every Hermitian unitary R other than ±I; Q_I costs no query. The free steps used are F_K = (I − P) ⊗ I + P ⊗ K with K unitary.

Put w = e^{iθ}. A state is a 2 × 2 matrix M(w), with rows u, t and columns the basis of the extra qubit, whose entries are Laurent polynomials in w. With v = (1, −i)^T and v̄ = (1, i)^T,

  P = I/2 + (vv^T·w² + v̄v̄^T·w^{−2})/4,  |s⟩ = (v·w + v̄·w^{−1})/2.

Call M admissible of degree d (d odd) if M = Σ M_n w^n over odd n with |n| ≤ d and
* (a) the Frobenius norm satisfies ‖M(w)‖ = 1 for |w| = 1, where ‖M(w)‖² = Σ tr(M_n†M_{n′}) w^{n′−n} is read as a Laurent polynomial;
* (b) M_{−n} = Z M_n with Z = diag(1, −1);
* (c) the second column of M_n is the complex conjugate of the first column of M_{−n};
* (d) M_d = v·y^T for some vector y.

The phase-oracle state ψ(w) satisfies ψ_{−n} = Z ψ_n, since P(1/w) = Z P(w) Z, and its coefficient of w^{2m+1} is a multiple of v. Hence the pair M = (ψ, ψ̄)/√2, where ψ̄ has the coefficients conj(ψ_{−n}), is admissible of degree 2m + 1, and its first row has squared norm (|ψ_u|² + |ψ̄_u|²)/2 = |ψ_u|², the failure probability of ψ.

**Lemma.** If M is admissible of degree d ≥ 3, there are K and R as above such that Q_R F_K M is admissible of degree d − 2.

*Proof.* Vectors of the form (p, p̄) form a real plane V, and every rotation or reflection of V extends to a complex 2 × 2 matrix that is unitary, maps V to V, and for a reflection is Hermitian. Write D = K − I, so F_K M = M + P·M·D^T.
* The coefficient of w^{d+2} is (vv^T/4)·v·y^T·D^T = 0, since v^T v = 0.
* The coefficient of w^d is v·(y + D(y/2 + z/4))^T with z^T = v^T M_{d−2}. It vanishes if K g = h for g = y/2 + z/4 and h = z/4 − y/2.
* By (b), the coefficient of w^{2d−2} in ‖M(w)‖² equals 2 Re⟨y, z⟩, and by (a) it vanishes; so |g| = |h|.
* By (b) and (c), the first row of every M_n has the form (p, p̄) and the second row the form (q, −q̄). So y, z, g and h lie in V, and a rotation K of V with K g = h exists. Since P(w) is real for |w| = 1 and K maps V to V, χ = F_K M again satisfies (a), (b) and (c), and it has degree at most d − 2.
* Let a^T and b^T be the rows of χ_{d−2}. Then a and −i·b lie in V, and |a| = |b| by the coefficient of w^{2d−4} in ‖χ(w)‖². A reflection of V, or the identity, maps −i·b to −a; let R be the corresponding Hermitian unitary, so R b = −i·a. Then Q_R χ has rows a^T and −i·a^T at degree d − 2, which is (d), and (a) to (c) still hold. □

Applying the lemma m times leaves an admissible state of degree 1, which by (b) and (d) is |s⟩·a_0^T with |a_0| = 1. If (K_j, R_j) comes from the j-th use of the lemma, then, since Q_R^{−1} = Q_R and F_K^{−1} = F_{K†},

  M = F_{K_1†} Q_{R_1} F_{K_2†} Q_{R_2} ⋯ F_{K_m†} Q_{R_m} (|s⟩ ⊗ a_0)

for every θ, an algorithm with at most m standard queries whose failure probability ‖(⟨u| ⊗ I)M‖² equals that of ψ at every θ, in particular at sin²θ = k/N for every k. □

## Proof of Theorem 7

By Jordan's lemma, H is an orthogonal sum of subspaces invariant under P and Π, of dimension 1 or 2. On a 2-dimensional block both are rank one, and there is an orthonormal basis u, t of the block with Π = |t⟩⟨t| and P = |p⟩⟨p|, p = cos θ·u + sin θ·t, 0 < θ < π/2. A 1-dimensional block inside the range of P is spanned by a vector p with Πp = 0 or Πp = p, which is the same picture at θ = 0 or θ = π/2 after adding a formal second vector, as in the proof of Theorem 6. Since P is block diagonal, the range of P is the orthogonal sum of its intersections with the blocks, each spanned by one such vector p.

On a block, the computation of the proof of Theorem 6 applies with |s⟩ replaced by p, and the pair (V₊p, V₋p)/√2 is the admissible matrix M of that proof, since V₋ has the conjugate phases and the basis u, t is real. In the lemma, the vectors g and h lie in the real plane V and have equal length, so besides a rotation there is also a reflection K of V with K g = h (the identity if g = h). Its extension is a Hermitian unitary, so F_K = (I − P) ⊗ I + P ⊗ K is C_P NOT conjugated by a unitary on the extra qubit, one call, or no call if K = I. With this choice the lemma and the closing formula hold word for word. The resulting K_j, R_j and a_0 depend only on the phases, not on θ, so one circuit acts correctly on every block at once, and by linearity on every ψ in the range of P. The gates are computed classically from the phases; this computation loses digits with growing m and is carried out in high precision. □

## Numerical checks

`sim/qsplp.py` solves the phase-oracle problem exactly as a linear program: minimize max_k |√(1 − k/N)·b(k)| over b of degree m with b(0) = 1, with the continuum condition imposed on a grid of spacing 1/8.

For N = 1600:

| m | 40 | 80 | 120 | 160 | 200 |
|---|---|---|---|---|---|
| ln(1/ε) of the phase-oracle optimum | 2.72 | 6.95 | 12.54 | 20.10 | 29.49 |
| divided by m²/N | 2.72 | 1.74 | 1.39 | 1.26 | 1.18 |
| bound ln(N K_{m+1}) of Theorem 1 | 8.08 | 11.57 | 16.69 | 23.80 | 32.94 |

The ratio ln(1/ε)/(m²/N) approaches 1 from above, and every value stays below the bound ln(N K_{m+1}) of Theorem 1. `sim/construct2.py` builds the polynomial of the proof of Theorem 2, with the cutoff u* replaced by a free parameter u_max, since the range of Theorem 2 starts near N = 5·10⁸. It asserts the distinct integer zeros, the block {1, …, A} and (1 − x/N)·b(x)² ≤ 1 on a grid of step 1/8. For N = 102400 and u_max = 16 it reaches ln(1/ε)/s = 1.0065 (s = 100) and 0.9985 (s = 400) with degree at most D, and 0.9614 for s = 100 and u_max = 64, where the leftover mass near W costs more at this size.

## Lean

`lean/SmallErrorSearch/Basic.lean` (Lean 4, Mathlib) proves, with only the standard axioms (`axioms.txt`):

* `K_closed`: K_d = P_{d+1} − 1 for d < N, from the closed form of φ_j(0)².
* `P_le_exp`: P_{d+1} ≤ exp((d + 1)²/(N − d)).
* `christoffel_of_cert`: a weight vector that reproduces p(0) for all polynomials of degree at most d, with squared norm at most K_d, gives q(0)² ≤ K_d Σ_k q(k)².
* `poly_bound`, `search_lower_bound`: a real polynomial of degree d < N with r(0) = 1 and |r(k)| ≤ √ε on {1, …, N} forces 1/ε ≤ N(P_{d+1} − 1) < N exp((d + 1)²/(N − d)), assuming the Christoffel bound `ChristoffelBound N d`.
* `eval_zero_sq_le`, `or_degree_lower`: the same bound r(0)² ≤ N K_d δ², and (1 − ε)² ≤ N(P_{d+1} − 1)ε² for the approximation of OR (lower bound of Theorem 4).
* `christoffel_8_2`, `search_lower_bound_content`, `or_degree_lower_content`: the Christoffel bound holds for N = 8, d = 2 with the exact constant K_2 = 109/56, and the conclusions exclude ε = 10⁻² (search) and ε = 1/10 (OR) there.

`lean/SmallErrorSearch/Christoffel.lean` removes the hypothesis `ChristoffelBound N d`, with only the standard axioms:

* `wt_moment`, `wt_sq_sum`: with H(x) = ∏_{j=1}^{d}(x + j)·∏_{j=0}^{d}(N − j − x) and F its (d + 1)-st backward difference, the weights w_k = −F(k)/H(0) reproduce p(0) for every polynomial of degree at most d and have Σ_k w_k² = K_d exactly, for every d < N; the proof is summation by parts.
* `christoffel`: `ChristoffelBound N d` for every d < N.
* `search_lower_bound_uncond`, `or_degree_lower_uncond`: the bounds of `search_lower_bound` and `or_degree_lower` with no hypothesis beyond d < N.
* `christoffel_sharp_8_2`, `search_lower_bound_uncond_content`: the kernel polynomial (5x² − 51x + 109)/56 attains equality in the Christoffel bound for N = 8, d = 2, and the unconditional search bound excludes ε = 10⁻² there.

`lean/SmallErrorSearch/Theorem1.lean` proves Theorems 1 and 4 from the polynomial method, with only the standard axioms:

* `univariate_of_polynomialMethod`: amplitudes of degree at most T in the input bits give, through the factor (1 − x_i), symmetrization and the Cauchy-Schwarz inequality, a real polynomial r of degree at most T + 1 with r(0) = 1 and |r(k)| ≤ √ε on {1, …, N}.
* `theorem1`, `theorem1_log`: 1/ε ≤ N(P_{T+2} − 1) < N exp((T + 2)²/(N − T − 1)) and (T + 2)² > (N − T − 1) ln(1/(Nε)) for T + 2 ≤ N; `theorem1_asymp`: N L (1 − √(L/N))(1 − ln N/L) ≤ (T + 2)² for ln N ≤ L ≤ N, the explicit form of Q_ε(N) ≥ (1 − o(1))√(NL).
* `theorem4`, `gridMax_bounds`: ε_D = 1/(1 + e^G) with ½ ln K_D ≤ G ≤ ½ ln(N K_D), with ε_D and e^G defined as infimum and supremum; the symmetrization of OR is proved, and the kernel polynomial interpolates the Christoffel weights.
* `polynomialMethod_satisfiable`, `theorem1_satisfiable`, `theorem1_asymp_satisfiable`, `polynomialMethod_content`, `theorem4_content`: the hypotheses hold together at small N, no 1-query algorithm on N = 8 reaches failure 1/100, and 1/5 < ε_2 < 1/2 for N = 8.

`lean/SmallErrorSearch/Transfer.lean` proves Theorems 6 and 7, with only the standard axioms:

* States on one block are Laurent polynomials in w = e^{iθ} with 2 × 2 complex coefficients; `ev_Phat`, `ev_sOf` and `ev_circ` show that evaluation at w = e^{iθ} gives P = |p⟩⟨p|, p = cos θ·u + sin θ·t, and the circuit on the block.
* `Adm M d` is admissibility (a) to (d) of the proof of Theorem 6, with (a) as the coefficient identities Σ_n tr(M_n† M_{n+k}) = [k = 0]; `gram_op` shows that (a) is kept by every (I − E) ⊗ I + E ⊗ U with E a self-adjoint idempotent and U unitary.
* `peel`: an admissible M of degree d ≥ 3 gives reflections K, R (the identity or [[0, b], [b̄, 0]] with |b| = 1) such that Q_R F_K M is admissible of degree d − 2; `adm_prep` shows that the pair (V₊ p, V₋ p)/√2 is admissible of degree 2m + 1.
* `block_transfer`: for every phase list there are a unit vector a_0 and m pairs of reflections such that, for every θ, the circuit maps p(θ) ⊗ a_0 to (V₊ p ⊗ |0⟩ + V₋ p ⊗ |1⟩)/√2; `theorem6` gives the failure probability of the generalized amplitude-amplification state at every θ.
* `theorem7`: the same a_0 and reflections work for linear maps P, Π on every complex vector space H with `JordanData P Π`, for every ψ with Pψ = ψ.
* `jordanData_block`, `not_adm_zero`, `block_content`: the hypothesis `JordanData` holds for a single block, the zero state is not admissible, and no product state p(θ) ⊗ a equals the pair for the phases (π/2, π/2), so the conclusion is not an identity.

`lean/SmallErrorSearch/UpperBound.lean`, with `UBCheb.lean`, `UBReplace.lean` and `UBRiemann.lean`, proves the upper bound of Theorem 2 with leading constant 1, with only the standard axioms:

* `failProb N k ph` is the failure probability of the generalized amplitude-amplification iterates with phases `ph` on the plane of the marked and unmarked superpositions; `bZ Z x = ∏_{z ∈ Z}(1 − x/z)`.
* `poly_exists`, `upper_bound_J`: for J ≥ 3 and J⁴ ≤ L ≤ N there is a polynomial b with b(0) = 1, positive zeros, degree at most (1 + 3/J)√(NL) + J, (1 − x/N)·b(x)² ≤ 1 on [0, N] and (1 − k/N)·b(k)² ≤ e^{−L} for k = 1, …, N. The proof superposes J rescaled Chebyshev polynomials on [w_j, N], w_j = L j²/(4J²), whose zeros are at least as dense as the integers on [1, L/4] by a Riemann sum for the quarter disc, and replaces the smallest zeros by the integers 1, …, r.
* `upper_bound`: for 81 ≤ L ≤ N there is a phase sequence of length at most √(NL)·(1 + 5L^{−1/4}) with failure at most e^{−L} for every k = 1, …, N; `upper_bound_log`: for N ≥ 8104 and (ln N)² ≤ L ≤ N/(8(ln N)⁴) the length is at most √(NL)·(1 + 5/√(ln N)).
* `qsvtRealization_nil`, `failProb_nil_gt`, `poly_exists_content`, `upper_bound_admissible`, `upper_bound_log_admissible`: the hypothesis holds for the empty sequence, the empty sequence fails at k = 1 with probability above e^{−L}, every admissible b has a zero, and both parameter ranges are non-empty.

Assuming: `PolynomialMethod N T ε`, the amplitudes of a T-query algorithm are polynomials of degree at most T in the input bits [5, Lemma 4.1], for both oracle models since O_β is affine in the bits; `QSVTRealization N`, the realization of the failure probability (1 − k/N)·b(k)² by m generalized amplitude-amplification iterates for every b of degree m with b(0) = 1, positive real zeros and (1 − x/N)·b(x)² ≤ 1 on [0, N], from [3, Theorems 3 and 17]; `JordanData P Π`, the decomposition of two projectors into common invariant blocks of dimension at most 2 (Jordan's lemma), in the form of vectors u_i, t_i and angles θ_i with P u_i = cos θ_i·p_i, P t_i = sin θ_i·p_i, Π u_i = 0, Π t_i = t_i and range P inside the span of the p_i. Not formalized: the error term C/ln N of Theorem 2 (Lean has 5/√(ln N)), Theorem 5 (proved above), and the unitarity of the circuit of Theorem 7 on H, which is shown on each block.

## Files

* `sim/check_christoffel.py`: exact check of φ_j(0)² and of the sandwich ½ ln K_d ≤ G ≤ ½ ln(N K_d) against the linear program.
* `sim/gram_closed.py`, `sim/gramlp.py`: exact orthonormal basis and the discrete extremal problem.
* `sim/qsplp.py`: the phase-oracle optimum (table above).
* `sim/ordeg.py`: the optimal approximation error of OR by linear programming, with the bounds of Theorem 4 asserted for N = 20, 60, 120.
* `sim/equil.py`: the equilibrium measure, mass balance and potential −1/2.
* `sim/construct2.py`: the explicit polynomial of the proof of Theorem 2, with its assertions.
* `sim/kernel_offgrid.py`: the weighted kernel polynomial on the continuum.
* `sim/standard_transfer.py`: Theorem 6. For random phase-oracle sequences it builds the conjugate pair, runs the layer reduction of the lemma in 80 or 120 digit arithmetic, asserts that every R is a Hermitian unitary and that every reduction step lowers the degree, and rebuilds the standard-oracle circuit; the failure probabilities agree to below 10⁻⁷⁰ on a grid of θ for m up to 48.
* `sim/general_projectors.py` with `sim/bothrefl.py`: Theorem 7. For random complex projectors P and Π of different ranks, with and without common vectors, and a random ψ in the range of P, it builds the circuit with one Π-controlled and one P-controlled reflection of the extra qubit per phase pair and asserts that it maps ψ ⊗ a_0 to the pair, with at most m calls of each, for m = 1, 3, 6, 10.
* `sim/descent.py`: Theorem 5. It checks the query count of the fixed-point search by simulating its two-dimensional sequence, checks the stage bound p_i against a Monte Carlo run of the descent, and evaluates the worst-case query count of the algorithm with optimized parameters (the table above).
* `sim/descent_cert.py`: Theorem 5. For every entry of the table it recomputes the stage parameters and checks, in mpmath interval arithmetic, the condition on the length of each fixed-point search and p_i ≤ ε/2^{k+1} for each stage, with the Poisson tails bounded by a finite sum and a geometric remainder.

## References

[1] H. Buhrman, R. Cleve, R. de Wolf, C. Zalka. Bounds for small-error and zero-error quantum algorithms. FOCS 1999, arXiv:cs/9904019.
[2] C. Zalka. A Grover-based quantum search of optimal order for an unknown number of marked elements. arXiv:quant-ph/9902049.
[3] A. Gilyén, Y. Su, G. H. Low, N. Wiebe. Quantum singular value transformation and beyond. STOC 2019, arXiv:1806.01838.
[4] T. J. Yoder, G. H. Low, I. L. Chuang. Fixed-point quantum search with an optimal number of queries. Phys. Rev. Lett. 113, 210501 (2014).
[5] R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. J. ACM 48 (2001).
[6] R. Koekoek, P. A. Lesky, R. F. Swarttouw. Hypergeometric Orthogonal Polynomials and Their q-Analogues. Springer, 2010.
[7] E. A. Rakhmanov. Bounds for polynomials with a unit discrete norm. Ann. of Math. 165 (2007), 55-88.
[8] C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
[9] Q. Wang, M. Ying. Quantum algorithm for lexicographically minimal string rotation. Theory Comput. Syst. (2024), arXiv:2012.09376.
[10] Y. Hamoudi. Quantum sub-Gaussian mean estimator. ESA 2021, LIPIcs 204, 50:1-50:17.
[11] M. de Graaf, R. de Wolf. On quantum versions of the Yao principle. STACS 2002.
[12] G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemp. Math. 305 (2002), arXiv:quant-ph/0005055.
[13] C. Sünderhauf. Generalized quantum singular value transformation. arXiv:2312.00723.

## Use of AI

The results, proofs, scripts and Lean files in this folder were developed with Claude Opus 5.5 (Anthropic) and checked with scripts and the Lean proof assistant.
