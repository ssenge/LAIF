# Quadratic polynomials behind the Legendre symbol

Written 6 Nov 2026.

Given oracle access to x ↦ χ(f(x)) for an unknown polynomial f over a finite field, with χ the Legendre symbol (or another multiplicative character), the task is to find f. For linear f this is the shifted Legendre symbol problem, which van Dam, Hallgren and Ip [1] solved in quantum polynomial time. For degree d ≥ 2, Russell and Shparlinski [2] showed that O(d) quantum queries suffice, but no time-efficient quantum algorithm was known; the question is stated as open in the survey of Childs and van Dam [3]. Ivanyos, Karpinski, Santha, Saxena and Shparlinski [4] give a quantum algorithm with classical queries in time about e^{d/2} for the oracle x ↦ f(x)^e, which is about p for quadratics under the Legendre symbol, e = (p − 1)/2. For quadratics, classical collision methods in the style of [7, 8, 12] reach about √p, and quantum collision search about p^{1/3} (Section 2). Superposition access to the oracle is assumed, as in [1, 2]. In two or more variables the problem becomes easier for a quantum computer: Theorem 3 recovers quadrics in polynomial time.

**Theorem 1 (hidden constant term).** Let F be a finite field with q elements, χ a nontrivial multiplicative character of F, and f = h − D with h ∈ F[X] known of degree 1 ≤ d < q and D ∈ F unknown. A quantum algorithm with one oracle call (two for a non-real χ) and poly(d, log q) further operations outputs D, in the ideal circuit, with probability exactly

  Σ_{j ≥ 0} |H_j ∖ {D}|² / q²  ≥  (1 − d/q)² / d,

where H_j is the set of values y with more than j preimages under h. For a monomial h = x^d this is about 1/gcd(d, q − 1), and for every quadratic h over a field of odd characteristic it is about 1/2. In particular, a monic quadratic x² + bx + c with known b is recovered in polynomial time.

**Theorem 2 (all squarefree monic quadratics).** Let p be an odd prime and χ the Legendre symbol. A quantum algorithm recovers every monic squarefree quadratic f over F_p from the oracle x ↦ χ(f(x)) in time and query count 2^{O(√log p)}, with O(log p) quantum space and 2^{O(√log p)} classical space.

**Theorem 3 (quadrics in n ≥ 2 variables).** Let F be a finite field with q elements, q odd, χ its quadratic character, n ≥ 2, and f ∈ F[x₁, …, x_n] of degree 2 whose quadratic part and whose homogenization are nondegenerate; equivalently f(x) = (x + s)ᵀA(x + s) − D with A symmetric invertible and D ≠ 0. A quantum algorithm finds s, A/D and χ(D), hence f up to a nonzero square factor, from the oracle x ↦ χ(f(x)) with O(n² + log(1/δ)) queries and poly(n, log q, log(1/δ)) time, except with probability δ + O((n² + log(1/δ))/q). The matrix A need not be known.

Since χ(c²f) = χ(f), the oracle does not distinguish f from its square multiples, and Theorem 3 recovers f up to exactly this ambiguity. The core of Theorem 3 is an exact formula: for n even and every k ∈ Fⁿ,

  Σ_x χ(f(x)) ψ(k·x) = Gⁿ χ(−D det A) Σ_{y ∈ F, y² = D kᵀA⁻¹k} ψ(y − k·s),

with G the Gauss sum. Each Fourier coefficient is a sum of at most two characters. Along a line k = λk₀ their frequencies λ(±r − k₀·s), r² = D k₀ᵀA⁻¹k₀, are linear in λ, so a second Fourier transform over λ reads off w = ±r − k₀·s, and (w + k₀·s)² = k₀ᵀ(DA⁻¹)k₀ is a linear equation in s and ssᵀ − DA⁻¹. For n = 1 the corresponding sum is a Kloosterman sum with no such form (remark in Section 2); in even dimension the Legendre symbol adds one more quadratic Gauss sum and turns it into a Salié sum. Odd n reduces to n − 1 through hyperplane sections.

The method of Theorem 2 writes f(x) = (x + s)² − D with D ≠ 0. The function χ(f(x)) is symmetric under the reflection x ↦ −2s − x. For random offsets a₁, …, a_m with m = O(log p), the vectors

  f₀(x) = (χ(f(x + a_i)))_i,  f₁(x) = (χ(f(−x − a_i)))_i

satisfy f₁(x) = f₀(x − 2s) exactly, and f₀ is injective with high probability by the Weil bound. The injectivity makes the labels of the resulting coset states exactly uniform. This is the abelian hidden shift problem on Z_p with injective functions, equivalent to the dihedral hidden subgroup problem, which Kuperberg's sieve [5, 6] solves in time 2^{O(√log p)}. Theorem 1 then gives D, and a classical test on random points confirms f. The squarefree condition excludes f = (x + s)², where χ(f(x)) = 1 except at one point and Ω(√p) queries are necessary.

Status: Claim for the circuits and running times; the exact distributions and the success and failure bounds of Theorems 1 and 3 and the cost bound of Theorem 2 (from the two hypotheses) are in Lean. Theorem 1 and the reduction of Theorem 2 are also checked by exact state-vector simulation, and the sieve and phase estimation by a label-level simulation for primes up to 2³². Theorem 3 is checked by exact state-vector simulation of the whole algorithm for n = 2, 3, 4, 5.

## Before and after

| Category | Problem | Before | After | Scope | Status |
|---|---|---|---|---|---|
| Quantum algorithms, algebraic problems | Recover a quadratic polynomial f in n ≥ 2 variables over F_q, q odd, with nondegenerate quadratic part and homogenization, from χ(f(x)), up to a square factor | O(n²) quantum queries without an efficient algorithm [2]; classical Õ(n²√q) and quantum Õ(n² q^{1/3}) by the collision methods of Section 2 on O(n²) lines | O(n² + log(1/δ)) queries and poly(n, log q, log(1/δ)) time, failure probability δ + O((n² + log(1/δ))/q) | Superposition oracle; A unknown | Claim; Fourier formula (diagonal A) and line lemmas in Lean; simulation |
| Quantum algorithms, algebraic problems | Reconstruct a monic squarefree quadratic f over F_p from χ(f(x)), χ the Legendre symbol | O(1) quantum queries without an efficient algorithm [2]; quantum time about p with classical queries [4]; classical O(p log p) [12]; classical Õ(√p) and quantum Õ(p^{1/3}) by collision search on the reflection symmetry (Section 2) | Time and queries 2^{O(√log p)} | Superposition oracle | Claim; identities in Lean; simulation |
| Quantum algorithms, algebraic problems | Recover the constant term D of f = h − D from χ(f(x)), h known of degree d, any nontrivial character of F_q | Linear h: polynomial time [1]; degree ≥ 2: classical poly(q) from all q values for deg f ≤ ε√q [16], otherwise as above | One query and poly(d, log q) time, success probability at least (1 − d/q)²/d, exactly computable | Superposition oracle, any finite field | Claim; success probability per measured rank in Lean; simulation |

## Prior work

The linear case and its quantum algorithm are from [1], with the shifted Legendre symbol conjectured classically hard there. The query complexity of reconstructing polynomials of degree d through character values is O(d) [2], and the time-efficient version is listed as open in [3]. [4] studies the oracle x ↦ f(x)^e with classical access and gives a quantum algorithm in time e^{d/2} poly(d log q) and a randomized one in time e^d poly(d log q). Classical key-recovery algorithms for the Legendre pseudorandom function and its higher-degree variant [7, 8, 12] use collisions among many classical queries; for degree 2, [12] gives O(p log p) Legendre symbol evaluations. A classical algorithm in time poly(q) recovers a polynomial of degree at most ε√q up to square factors from the full table of χ(f(x)), x ∈ F_q, even with a small constant fraction of errors [16]; it reads all q values, while the algorithms here make poly(log q) or 2^{O(√log p)} queries. Frixons and Schrottenloher [13] apply Kuperberg's hidden shift algorithm to the linear case with classical queries. Childs, Schulman and Vazirani [14] study hidden nonlinear structures, where Legendre symbols and Kloosterman sums also appear. Decker, Ivanyos, Santha and Wocjan [9] treat hidden symmetries under group actions for oracles whose level sets are exactly the orbits, which χ(f) is not; the vectors f₀ supply such an oracle here. Kuperberg's algorithms [5, 6] and Regev's polynomial-space variant [10] solve the dihedral hidden subgroup problem in subexponential time. Kloosterman sums appear as the Fourier coefficients of χ(x² − D); a quantum algorithm prepares a state with all of them as amplitudes in polynomial time, while estimating a single one takes time about √q [11]. The reduction above does not need them. The query bound of [2] extends to polynomials in several variables, as noted there; Theorem 3 adds time efficiency. Without it, the best methods known to us restrict f to O(n²) lines. On a line x₀ + λb the restriction is a univariate quadratic whose coefficient ratios are linear in the coefficients of f, so the collision methods of Section 2 give Õ(n²√q) classical and Õ(n² q^{1/3}) quantum cost, and Theorem 2 gives n² 2^{O(√log p)} over prime fields. In the hidden radius and hidden flat of centers problems of [14] the oracle is constant on whole spheres and distinguishes their centers, and the efficient cases there are in odd dimension, where Salié sums appear; for the single character value χ(f(x)) the parity is reversed and the efficient case is even dimension. Theorem 1 extends the method of [1] from χ(x + s) to χ(h(x) − D). To our knowledge, Theorems 1, 2 and 3 are new.

## 1. Theorem 1

Let ψ be a primitive additive character of F and g(χ, ψ) = Σ_k χ(k)ψ(k) the Gauss sum, with |g|² = q.

1. Prepare q^{−1/2} Σ_x |x⟩, query χ(f(x)) into a register, measure whether it is zero (it is not, with probability (q − #roots)/q), and apply the phase χ(f(x)) (for the Legendre symbol a sign, for other characters a phase followed by uncomputing the value with a second query).
2. Map x ↦ (y, j) with y = h(x) and j the rank of x among the roots of h(X) − y. This is reversible, since x is the j-th root of h(X) − y. It is computed by a randomized root-finding algorithm over F in poly(d, log q) time, run coherently with classically fixed random coins and with every output root checked by evaluating h; by Markov's inequality, for most choices of coins the circuit fails on a fraction of inputs that is exponentially small, which costs only an exponentially small loss of fidelity. Measure j.
3. The state is now proportional to Σ_{y ∈ H_j} χ(y − D)|y⟩. Apply the Fourier transform |y⟩ ↦ q^{−1/2} Σ_k ψ(ky)|k⟩, multiply by χ(k) (on the component k = 0, where χ(0) = 0, a flag is set and the run is discarded), apply the inverse transform |k⟩ ↦ q^{−1/2} Σ_z ψ(−kz)|z⟩ and measure.

The amplitude of the outcome D is q^{−1} times

  Σ_k χ(k)ψ(−kD) Σ_y φ(y)ψ(ky) = Σ_y φ(y) Σ_k χ(k)ψ(k(y − D)) = g(χ, ψ) Σ_y φ(y) χ⁻¹(y − D),

using Σ_k χ(k)ψ(ka) = χ⁻¹(a) g(χ, ψ) for every a, including a = 0. With φ(y) = 1_{H_j}(y) χ(y − D) the last sum is |H_j ∖ {D}|, and the norm of φ is √|H_j ∖ {D}|. So, given rank j, the run is kept and the outcome is D with probability |H_j ∖ {D}|/q. The rank j itself is measured with probability |H_j ∖ {D}|/N, where N = Σ_j |H_j ∖ {D}| = #{x : f(x) ≠ 0}, and N/q is the probability of step 1. Multiplying and summing over j gives Σ_j |H_j ∖ {D}|²/q². At most d ranks occur and Σ_j |H_j ∖ {D}| = N ≥ q − d, so by Cauchy-Schwarz the probability is at least (q − d)²/(d q²). A candidate D' is confirmed or rejected by comparing χ(h(x) − D') with the oracle on random points.

For h = x^d with g = gcd(d, q − 1), H_j is the subgroup of g-th powers (with 0 added for j = 0), so the probability is about 1/g. For a quadratic h in odd characteristic, the fibers have size two except at the vertex, and the probability is about 1/2. In characteristic 2, x² + c is a bijection and the probability is about 1.

## 2. Theorem 2

Write f(x) = (x + s)² − D with D ≠ 0, and put t = 2s.

1. **Injective encoding.** Choose m random offsets and set f₀(x) = (χ(f(x + a_i)))_i and f₁(x) = (χ(f(−x − a_i)))_i, each computed with m oracle calls into a value register. Since f(−x − a) = (−x − a + s)² − D = f(x − t + a), f₁(x) = f₀(x − t).
2. **Injectivity.** For x ≠ y the polynomials u(a) = f(x + a) and v(a) = f(y + a) are distinct monic squarefree quadratics, so uv has degree 4 and is not a constant times a square, and the Weil bound gives |Σ_a χ(u(a)v(a))| ≤ 3√p. The two polynomials share at most one root. Hence χ(u(a)) = χ(v(a)) for at most p/2 + 1.5√p + 1 values of a, a fraction β ≤ 1/2 + 2/√p. A union bound over pairs shows that f₀ fails to be injective for at most p²(βp)^m of the p^m offset tuples, so m = ⌈log(2p²)/log(1/β)⌉ = O(log p) gives an injective f₀ with probability at least 1/2. The bound β < 1 needs p > 16; smaller p are handled by exhaustive search.
3. **Coset states.** Preparing 2^{−1/2} Σ_{b, x} |b⟩|x⟩|f_b(x)⟩ and measuring the last register gives (|0⟩|x₀⟩ + |1⟩|x₀ + t⟩)/√2 for a uniformly random x₀. The Fourier transform on the second register and a measurement give a uniform label k and the qubit |0⟩ + ψ(kt)|1⟩: the input of the dihedral hidden subgroup problem on D_p.
4. **Sieve.** The algorithm of [5] or the second algorithm of [6] (quantum space O(log p)) finds t from 2^{O(√log p)} such states, so s = t/2.
5. **Constant term.** Theorem 1 with h(x) = (x + s)² gives D with probability about 1/2. A wrong candidate f' agrees with f on at most a fraction β of the points by the same Weil argument, so O(log p) random tests confirm the answer, and a failure (for example a non-injective f₀) is caught and the algorithm restarts.

Each coset state costs m oracle calls, since the value register is measured rather than uncomputed, so the total cost is 2^{O(√log p)}.

**Remark (one-query states).** The Fourier coefficients of χ(f) are ψ(−ks) times real Kloosterman-type sums that are even in k, so one query, a Fourier transform and a measurement of the pair {k, −k} already give a qubit |0⟩ + ψ(2ks)|1⟩. Its label then has a distribution proportional to the square of a Kloosterman sum, between 4·10⁻⁵ and 3.9 times uniform at p = 1009, and rescaling x does not change that, since the amplitude depends only on k. The injective encoding is used because it gives exactly uniform labels, the input for which [5, 6] are analysed.

**Collision baselines.** The windows W(x) = (χ(f(x + j)))_{j < L} and R(y) = (χ(f(y − j)))_{j < L} with L = O(log p) satisfy W(x) = R(−2s − x), so a collision between about √p classical samples of each gives s, and then χ(f(λz − s)) = χ(z² − D/λ²) lets a second collision against a table of (χ(z_j² − r))_j give D. This takes Õ(√p) classical time and queries. Storing p^{1/3} windows W, a random y has a matching R(y) with probability about p^{−2/3}, so Grover search finds one with about p^{1/3} queries, as in the method of Brassard, Høyer and Tapp [15]; the second collision is handled in the same way, which gives Õ(p^{1/3}) quantum time and queries.

## 3. Theorem 3

Let ψ be a primitive additive character of F (ψ(z) = e^{2πi Tr(z)/p}), G = Σ_t χ(t)ψ(t), so G² = χ(−1)q, write k·x = Σ_i k_i x_i, Q*(k) = kᵀA⁻¹k and B = DA⁻¹.

**Fourier coefficients (n even).** Expanding χ(u) = G⁻¹ Σ_t χ(t)ψ(tu) and completing the square gives

  Σ_x χ(f(x)) ψ(k·x) = G^{n−1} χ(det A) ψ(−k·s) Σ_{t ≠ 0} χ(t)^{n+1} ψ(−tD − Q*(k)/(4t)).

For n even the last sum is a Salié sum. Its value follows from the inverse statement, which uses only Gauss sums. Write the indicator of y² = D Q*(k) as q⁻¹ Σ_t ψ(t(y² − D Q*(k))). For t ≠ 0 the sum over y is χ(t)Gψ(−1/(4t)), the sum over k is a product of n shifted Gauss sums, χ(−tD)ⁿ = 1, and the remaining sum over t is Σ_t χ(t)ψ(α/t) = χ(α)G with α = f(x)/(4D); the term t = 0 vanishes. The result is

  q Σ_k Σ_{y² = D Q*(k)} ψ(y − k·(x + s)) = G^{n+2} χ(D det A) χ(f(x))  for every x,

and Fourier inversion turns it into

  (★)  G^{n+2} χ(D det A) Σ_x χ(f(x)) ψ(k·x) = q^{n+1} Σ_{y² = D Q*(k)} ψ(y − k·s),

which is the formula above, since G^{2n+2} = χ(−1)q^{n+1}.

**One run (n even).**

1. Prepare q^{−n/2} Σ_x |x⟩, query χ(f(x)), keep the outcome "nonzero" (probability 1 − |Z|/qⁿ ≥ 1 − 2/q, Z the zero set of f) and apply the sign. If the oracle returns a zero flag and a sign bit, one query does this, with the sign target in the state |−⟩; otherwise a second query uncomputes the value.
2. Apply the Fourier transform over Fⁿ and measure k. By (★) k has probability q^{−n} |Σ_{y² = D Q*(k)} ψ(y − k·s)|² / (1 − |Z|/qⁿ) ≤ 4/(qⁿ − 2q^{n−1}).
3. If k = 0, discard the run. Otherwise write k = λk₀ with λ the first nonzero coordinate of k, and keep k₀. The map is reversible, so this amounts to measuring the direction k₀ and leaving λ in superposition. If D Q*(k₀) = r² with r ≠ 0, the amplitudes on the line are proportional to ψ(λ(r − k₀·s)) + ψ(λ(−r − k₀·s)) for λ ≠ 0. If Q*(k₀) = 0 they are proportional to ψ(−λk₀·s). Directions with D Q*(k₀) a nonsquare have probability zero.
4. Apply the Fourier transform over F to λ and measure w. The amplitude at λ = 0 is zero. On a line with r ≠ 0 the amplitude of w = ±r − k₀·s is (q − 2)/√(2q(q − 2)), so each sign has probability (q − 2)/(2q). On an isotropic line, w = −k₀·s has probability (q − 1)/q, and the equation below holds there too, with both sides 0.

Except with probability 2/q, the outcome satisfies (w + k₀·s)² = k₀ᵀBk₀, that is

  w² + 2w (k₀·s) + k₀ᵀ M k₀ = 0,  M = ssᵀ − B,

a linear equation in the d = n + n(n+1)/2 unknowns (s, M).

**Rank.** Take a nonzero (s′, M′) in the solution space of the homogeneous equations so far. A new sample removes it unless 2w(k₀·s′) + k₀ᵀM′k₀ = 0. If that held for both roots ±r, then k₀·s′ = 0 and k₀ᵀM′k₀ = 0, which puts k in a hyperplane or in the zero set of a nonzero quadratic form. That set has at most 2q^{n−1} points, so by step 2 its probability is at most 8/(q − 2). Isotropic directions have probability at most 2/(q − 2), and k = 0 at most 1/(q − 2). On every other direction one of the two roots, of probability (q − 2)/(2q), removes (s′, M′). A run therefore lowers the dimension of the solution space with probability at least

  (1 − 2/q)(1 − 11/(q − 2))(q − 2)/(2q) ≥ 1/4  for q ≥ 62,

whatever happened in earlier runs, since each run starts from a fresh state. The number of successful runs dominates a binomial with mean N/4. The multiplicative Chernoff bound with μ = N/4 and ε = 1 − d/μ shows that N = 8d + 16 ln(1/δ) runs reach full rank except with probability δ, and all N samples are correct except with probability 2N/q. The solution gives s and B = ssᵀ − M. One classical query, χ(f(−s)) = χ(−D), gives χ(D). The output is c((x + s)ᵀB⁻¹(x + s) − 1) with χ(c) = χ(D), which equals (c/D) f, and c/D is a square.

**Odd n ≥ 3.** On an affine hyperplane H = x₀ + P F^{n−1}, f restricts to a quadratic in n − 1 variables, an even number.

- **Nondegeneracy.** Let H = {x : ν·x = β}. The restriction has a nondegenerate quadratic part exactly when Q*(ν) ≠ 0, and its constant term is D_H = D − (β + ν·s)²/Q*(ν). For a random normal ν the first fails with probability at most 2/q. Given ν, at most two of the q values of β give D_H = 0. Further events of probability O(1/q) are also excluded: P not of rank n − 1, two parallel hyperplanes that coincide, two normals that are dependent, and a degenerate section through −s.
- **The centre −s.** The even case gives the centre c_H of the restriction. The gradient of f at c_H is normal to H, so A(c_H + s) is a multiple of the normal ν of H, and c_H lies on the line −s + F·A⁻¹ν. Two parallel hyperplanes give this line, and two normals give two lines that meet in −s.
- **The matrix A/D.** On a hyperplane through −s the restriction is yᵀ(PᵀAP)y − D. The even case then gives D(PᵀAP)⁻¹, that is, the Gram matrix Pᵀ(A/D)P. Three hyperplanes in general position determine A/D. This holds for the three coordinate directions x₁, x₂, x₃, hence for random hyperplanes except with probability n(n + 1)/q.

This takes seven runs of the even algorithm, each with failure probability δ/7.

**Cost.** One run uses one or two queries (step 1), n Fourier transforms over F (over the additive group, with the trace pairing) and the normalization k ↦ (λ, k₀), all in poly(n, log q). The linear algebra takes O(n⁶) operations in F. The query count is O(n² + log(1/δ)).

## 4. Measurements

[`sim/dstep_check.py`](sim/dstep_check.py) ([log](sim/dstep_check.log)) runs the algorithm of Theorem 1 as an exact state vector over F_p for p up to 20011, with h = x², x³, x⁶ and random monic h of degree 2 to 5, including the rank register and its measurement. The probability of the outcome D agrees with Σ_j |H_j ∖ {D}|²/p² to 10⁻¹⁵ in every case: about 1/2 for quadratics and random h, about 1/3 and 1/6 for x³ and x⁶ when 3 and 6 divide p − 1.

[`sim/shift_check.py`](sim/shift_check.py) ([log](sim/shift_check.log)) checks f₁(x) = f₀(x − 2s) on all of F_p and the injectivity of f₀ for p = 1009, 7919, 65537: always injective at m = 3 log₂ p, in about half the instances near the m given by the union bound (26, 29, 34), never at m ≤ 16. It also checks the form of the coset states.

[`sim/fourier_check.py`](sim/fourier_check.py) ([log](sim/fourier_check.log)) checks the Fourier formula of Theorem 3 at every k, including isotropic and nonsquare directions, for n = 2 (p = 7, 11, 13, 31) and n = 4 (p = 5, 7), with random symmetric invertible A: the largest deviation is 10⁻¹³.

[`sim/multivar.py`](sim/multivar.py) ([log](sim/multivar.log)) runs the whole algorithm of Theorem 3. Each run's measurement distributions are computed exactly from a state vector built from the oracle table alone. The recovery uses only the measured (k₀, w) and oracle values, and it restarts when a classical check at random points fails. The output f̂ satisfies χ(f̂(x)) = χ(f(x)) at every point in all 48 trials: n = 2 (p = 101, 211), n = 4 (p = 17, 31), n = 3 (p = 31, 61) through hyperplanes, and n = 5 (p = 13). For n = 2 a typical recovery takes 5 runs. At small p the per-sample error 2/p meets about n² unknowns, so more restarts are needed (thousands of runs for n = 5, p = 13).

[`sim/sieve.py`](sim/sieve.py) ([log](sim/sieve.log)) is a label-level simulation of a dihedral-type sieve on Z_p followed by iterative phase estimation: combining two coset qubits gives the sum or difference of their labels with probability 1/2 each, independently of t, and only the final measurements depend on t. A random hidden t is recovered in every run for primes near 2¹⁶, 2²⁰, 2²⁴, 2²⁸ and 2³². At these sizes the number of oracle calls (10⁷ to 3·10⁸) is far above the collision baselines (about 10⁷ classical queries at 2³²); the gain is asymptotic.

## 5. Limits

- Superposition access to the oracle is needed, as in [1, 2]. With classical access only, [4] applies.
- Theorem 3 needs a nondegenerate quadratic part and D ≠ 0, the case of a nonsingular quadric. Its failure probability contains a term O((n² + log(1/δ))/q), so it is stated for q large compared with n². A classical check of the candidate at random points, together with a Weil-type bound for χ(f f̂), would reduce the failure probability to δ by restarts, as the simulation does.
- Theorem 2 runs in subexponential, not polynomial, time; it reaches the dihedral hidden subgroup problem, for which no polynomial-time algorithm is known. Its advantage over the collision baselines is asymptotic.
- Degrees d ≥ 3 with all coefficients unknown are not covered, in one or more variables; Theorem 1 covers any degree when only the constant term is unknown.
- Theorem 2 is stated for prime fields and the Legendre symbol; Theorem 1 holds over every finite field and for every nontrivial multiplicative character.

## 6. Formal verification

[`lean/`](lean/) is a Lean 4 library on Mathlib (Lean 4.36.0-rc1, Mathlib revision pinned in `lean/lakefile.toml`), with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound), listed in [`lean/axioms.txt`](lean/axioms.txt). Build with `lake build` in `lean/`. The quantum circuits enter through the exact probability distributions that they produce: the amplitudes and the probabilities of the measured outcomes are computed in Lean from the Fourier formulas, and the claims are proved about these distributions. Each main theorem has a non-vacuity lemma that gives an instance of its hypotheses and a case in which its conclusion fails without a hypothesis.

| Part | Theorems |
|---|---|
| Σ_k χ(k)ψ(ka) = χ⁻¹(a) g(χ, ψ) for all a, over any finite field and nontrivial χ; amplitude of the outcome D; \|g(χ, ψ)\|² = q | `sum_char_mul_add`, `amplitude`, `normSq_gaussSum`, `normSq_char`, `normSq_state` |
| Theorem 1, exact success probability Σ_j P(j) P(D \| j) with P(D \| j) = \|H_j ∖ {D}\|/q, and the bound (1 − d/q)²/d, for every h of degree 1 ≤ d < q | `LegF.theorem1`, `LegMain.theorem1`, `theorem1_content` |
| Theorem 2, reflection symmetry, injectivity of f₀ for all but a 1/2 fraction of the offset tuples (m ≥ 200 (ln p + 1) offsets), exactly uniform labels, success probability ≥ 1/16 per round for every odd prime, and time, queries and quantum space 2^{O(√log p)} in a cost model with the decoder cost of the dihedral algorithm as a named hypothesis, assuming the Weil bound and the dihedral hidden subgroup algorithm | `quad_reflect`, `f1_eq_shift`, `card_not_injective_le`, `U08X_Main.theorem2`, `U08CM_Main.theorem2`, `theorem2_content` |
| Theorem 3, Gauss sums in odd characteristic, the exact Fourier formula (★) for every symmetric invertible A, the distribution of one run (direction, line states, peak probabilities, Parseval, Schwartz–Zippel count), the cone bound and the Chernoff bound for the rank of the samples, and the equivalence of the output with f up to a square factor | `sum_psi_sq`, `sum_psi_quad`, `fourier_coeff`, `LegA.fourier_formula_general`, `LegB.*`, `LegWhole.*`, `LegModel.*` |
| Theorem 3 for n even: M ≥ 8d + 16 ln(1/δ) independent runs, d = n + n(n+1)/2, recover (s, ssᵀ − DA⁻¹) and then χ(f̂) = χ(f) on all of Fⁿ with failure probability at most δ + 2M/q, for q ≥ 62 | `LegMain.theorem3_even`, `theorem3_even_explicit`, `theorem3_even_content`, `theorem3_even_fails_without_runs` |
| Theorem 3 for n odd: the hyperplane reduction, and for every generic choice of the two normals and offsets (independent normals, Q\*(ν) ≠ 0, D_H ≠ 0 on the four phase-1 hyperplanes) failure probability at most δ + 14M/q for q ≥ 62 and M ≥ 8d + 16 ln(7/δ), d = m + m(m+1)/2 with n = m + 1 | `LegE.*`, `LegOdd.*`, `LegMain.theorem3_odd`, `theorem3_odd_content` |

The circuits of Theorem 1 and of the coset step of Theorem 2 are formalized as unitaries on finite state spaces (`LegCirc`): states are vectors on finite index types, the gates are the explicit maps (query with phase and a flag for the zero branch, the coherent map x ↦ (h(x), rank), the Fourier gate over F_q, multiplication by χ, the inverse Fourier gate), each gate preserves the norm (`stateFinal_nrm`, `cosetFinal_nrm`), and the final amplitude and the distribution of the measured outcome are those of Section 1 (`stateFinal_eq`, `circuit_prob`, `circuit_success`, `circuit_theorem1`; the coset state of Theorem 2 is `coset_state`). Coherent root finding is the named hypothesis `RankLabelling` (the map x ↦ (h(x), rank) is a bijection onto its image). Non-vacuity: `circuit_content`, `stateRank_fails_without_labelling`, `coset_fails_without_injectivity`.

The circuit of Theorem 3 for n even (steps 1 to 4 of Section 3) is formalized in the same way (`LegCirc3`): the oracle, the Fourier gate over F^n, the direction gate and the transform over the line parameter are isometries (`oracleFlagGateG_nrm`, `fourierGateN_nrm`, `dirGate_nrm`), the amplitude of the final state is the exact Fourier formula (`state4_apply`, `fcoef_eq`), the peak lemma holds for the circuit (`circuit_peak`), and its measurement distribution equals the model `LegModel.runProb` (`circuit_runProb`). Non-vacuity: `circuit_content`, `fourierGateN_fails_without_primitive`.

With the two normals and the offset drawn independently and uniformly, the probability that the choice is not generic (dependent normals, Q*(ν) = 0, or D_H = 0 on one of the four phase-1 hyperplanes) is at most 17/q, and the failure probability of Theorem 3 for odd n over the random choice is at most δ + (14M + 17)/q for q ≥ 62 (`LegGen.pr_not_generic`, `theorem3_odd_random`; non-vacuity `pr_not_generic_content`, `theorem3_odd_random_content`, `pr_not_generic_fails_n2`).

The circuit of Theorem 3 for odd n (`LegCirc4`) restricts the query to an affine hyperplane: `hEmbed` is the embedding F^(n-1) → F^n (injective, `hEmbed_injective`), the restricted query state is the push-forward of the even-n state of the restricted quadratic form (`state1_transfer`, `queryH_eq_push`), its norm is 1, and its measurement distribution equals the model of `LegOdd` (`hyperplane_runProb`, `hyperplane_circuit`), under the conditions Q*(ν) ≠ 0 and D_H ≠ 0 of Section 3. Non-vacuity: `hyperplane_content` (an instance over F_5 with n = 3), `embed_fails_without_rank`, `restricted_singular_instance`.

In Lean, the time, queries and quantum space of Theorem 2 are `U08CM_Main.theorem2`, a cost model in which the cost of the decoder of the dihedral algorithm is a named hypothesis (`DecoderCost`), and the success probability for every odd prime is `U08X_Main.theorem2`. `LegMain.theorem2` and `LegFix.theorem2_cost_model` bound the number of coset states and of rounds by 2^{O(√log p)} for p ≥ 17 and serve as lemmas for the injectivity of f₀ and the success of one round (`injective_offsets`, `roundSuccess_ge`); the inputs `Q1` and `θ` of `LegMain.theorem2` are parameters of the success analysis. `LegFix.theorem3_even_content_nontrivial` and `theorem3_odd_content_nontrivial` give instances (q = 241 and q = 8419) where the failure bound is below 1.

**Assuming:** the Weil bound for the quadratic character ([17, Theorem 5.41]) and the dihedral hidden subgroup algorithm of [5] (Theorem 1.1), both as named hypotheses `LegG.WeilBound` and `LegG.KuperbergDHSP`, used in Theorem 2 only; the time bound of Theorem 2 is a cost model in which the decoder cost is the named hypothesis `DecoderCost` of `U08CM_Main`.

- `LegG.WeilBound` and `U08X_Count.QuarticBound` are specialisations of [17, Theorem 5.41] to the quadratic character (degree two, respectively degree four with the bound 3√p).
- `LegG.KuperbergDHSP` is weaker than [5, Theorem 1.1]: it asserts the existence of a decoder with the stated success property, and the running time of the decoder is a free number T that the statement does not bound. The time bound enters only through `DecoderCost`.
- `U08CM_Main.DecoderCost` states the draws, gates and bits of the decoder as 2^{O(√log p)} and its quantum space as O(log p). The 2^{O(√log p)} cost is that of [5, Theorem 1.1]; the O(log p) qubit bound is not stated in [5] and is taken from [6, Algorithm 4.4 and Proposition 4.5].
- `LegCirc.RankLabelling` is an idealised primitive: an exact rank labelling of the roots of h(X) − y, as a bijection of the field onto the pairs (y, j) with j below the number of roots. It is the coherent root-finding step of the written proof, stated here as an exact bijection, and is not a published statement.

Modules `LegH`, `LegHCore`, `LegHPost`, `LegHQuadric`, `LegHSolve`: the classical post-processing as programs in a register machine with unit-cost field operations (a constant counts as one instruction, a zero pivot is repaired branch-free); the program for the constant term and its correctness (`halfProg_correct`), the test of the quadratic coefficients (`quadTest_correct`, `thm2Post_correct`), the nested step (`nestedBlocks_correct`), the elimination that solves the linear system for Theorem 3 (`elimProg_solves`, correct when the kernel is trivial), the polynomial cost bound of the post-processing of Theorem 3 (`thm3Post_cost_poly`) and the total cost of Theorem 2 as the sum of the decoder cost and the post-processing (`theorem2_total_cost`, instance `theorem2_total_instance_17`).

Modules `U08T1_Cost`, `U08T2_*`, `U08T3_*`: Theorem 1, operation count of the circuit (oracle calls, the classical primitives as named cost hypotheses polynomial in the degree and the bit length, combined with the exact output distribution of `LegCirc`); Theorem 2 for every odd prime (`theorem2_full` under the Weil bound and the dihedral hidden subgroup algorithm, as a supporting statement for the round analysis; the time and quantum space of Theorem 2 are `U08CM_Main.theorem2`, with the decoder cost as a named hypothesis: exhaustive search below p = 17 at cost 2^{C′√(log₂ p)}, and one round succeeding with probability at least 1/16 for p ≥ 17; the arithmetic of the resource bounds in `U08T2_Space`, a wrong candidate agrees with the correct one on at most 99/100 p points so that r independent tests pass for at most a (99/100)^r fraction in `U08T2_Wrong` (`wrong_agree_le`, `wrong_pass_fraction`), and the non-vacuity of the statement in `U08T2_Content`, e.g. `theta_range`, `wrong_pass_fails_no_tests`); Theorem 3 at the level of circuits (`U08T3_Even` for even n: the four stages are norm preserving, the measured pair has the distribution `LegModel.runProb`, a kept sample satisfies the sampled equation except with probability 2/q, the equation is linear in the unknowns, and with enough independent runs the linear system has the unique solution, except with probability δ + 2M/q; `U08T3_Odd` for odd n: every hyperplane run is a run of the even circuit of dimension n − 1 on the restricted quadric, the two-phase failure probability is at most δ + 14M/q; `U08T3_Content` gives instances and the failure of the conclusion once a hypothesis is dropped).

**Not formalized.** A machine model for the classical running time (offset sampling, root finding, linear algebra of cost O(n⁶), arithmetic mod p) and for the decoder of the dihedral algorithm, whose time and space enter as named hypotheses; the value-register gate of the two-call oracle for a non-real character (the circuit uses the single phase-and-flag gate); the failure of randomized root finding on an exponentially small set of inputs; for Theorem 2 the joint probability space of one round (the correct output with probability at least 1 − 1/p) and a gate-level count of the registers; for Theorem 3 with odd n the probability that the random choices are generic, which is proved in `LegGen`, and the constants 2 and 14 of the failure bound require q ≥ 62, while the statement is for all q with O(·); the simulations of Section 4 are numerical checks.

Modules `lean/U08CM_*` (Lean: cost model with named primitive costs): the query, gate and space accounting of Theorems 1 to 3 for all parameters of the statements (`U08CM_Main`: `theorem1`, `theorem2`, `theorem3`, `query_bounds`; bounds by powers of two with a common real scale in `U08CM_Generic`). The primitives are named hypotheses: coherent root finding and rank labelling (`RootFindingCost`, Theorem 1, step 2), uniform preparation, character phase and field Fourier transform (`PhaseCost`, `FourierCost`; the shifted character transform [1]), the character oracle (`OracleCost`), field operations and one-register transforms (`FieldCost`), the dihedral decoder (`DecoderCost`, [5, Theorem 1.1] and [6]) and the clean quadratic rank map with ancillary registers (`WorkspaceCost`). The modules cover the cost statements of the theorems; correctness and success probabilities are covered by the modules listed above.


Modules `lean/U08X_*`: Theorem 2, the success probability for every odd prime (`U08X_Main.theorem2`). A round samples offsets, measures the coset registers, decodes a shift, measures the hidden constant circuit and tests the resulting pair at fresh points; the first accepted pair is the output. For p ≥ 17 a correct acceptance has probability at least 1/16 per round (`round_good`), a wrong acceptance has probability at most 1/(16p) (`round_bad`), independent restarts terminate with probability one, and the output equals the hidden pair with probability at least 1 − 1/p; below seventeen the full table is searched (`search_correct`). The joint laws of the measurements and of the hidden constant circuit are in `U08X_Circuit`, the character tables, offsets and independent tests in `U08X_Count`, finite probability laws and independent repetitions in `U08X_Generic`. The named hypotheses are the dihedral decoder (`Dihedral`) and the degree four case of the Weil bound with character order two (`QuarticBound`, [17, Theorem 5.41]). `theorem2_content` and `quartic_three` give an instance in which the hypotheses hold. Together with the cost accounting of `U08CM_Main` this covers Theorem 2.

Modules `lean/U08Z_*` (Lean: cost model with named primitive costs; the primitives are uniform preparation, a character oracle, coherent evaluation and root ranking, rank and output measurements, forward and inverse Fourier transforms over the field, character phases and field arithmetic): Theorem 1. `U08Z_Main.theorem1` bounds the cost of one run by one oracle call (two for a non-real character) and a polynomial in d and log q further operations, with the coherent root finding (`RankLabelling`, `RootFindingCost`) and the Fourier transform cost (`FourierCost`) as named hypotheses. `U08Z_Values` gives the value of the success probability: the fibres of the power map have size at most gcd(d, q − 1) (`power_fibre_le`, `monomial_value`), and for a quadratic over odd characteristic precisely one fibre is a singleton, with the two surviving rank counts of sum q − m (`quadratic_vertex`, `quadratic_ranks`, `quadratic_value`). `monic_recovery` recovers a monic quadratic with known b, and `U08Z_Verify` compares a candidate with one character value (`comparison_iff`). `theorem1_content`, `values_content` and `monic_recovery_content` give instances and cases in which the conclusion fails.

Modules `lean/U08T3_Main`, `U08T3_Cost`, `U08T3_Random`, `U08T3_Recovery` (Lean: cost model with named primitive costs; the primitives are one character oracle call, a one-coordinate Fourier transform, field arithmetic, a linear solve and a rank or kernel computation): Theorem 3 for every odd field order q and every dimension n ≥ 2. `U08T3_Main.theorem3` shows that the number of queries is at most 700 (n² + log(1/δ)), that the total time is bounded by a polynomial in n, log q and log(1/δ) for fixed primitive costs, and that the reconstruction of the shift s, of A/D and of χ(D) fails with probability at most δ + 700 (n² + log(1/δ))/q, in the even case from the circuit of the even formula and in the odd case from four initial sections and three sections at the estimated centre. The failure bound is stated for the actual distributions of the circuit outputs. `theorem3_content` gives a concrete instance (q = 8419, n = 2, δ = 1/2) in which the bound is below one, and shows that the same bound fails for an invertible nonsymmetric matrix, so the symmetry hypothesis is needed.

## References

1. W. van Dam, S. Hallgren, L. Ip. Quantum algorithms for some hidden shift problems. SIAM Journal on Computing 36(3), 763-778, 2006. arXiv:quant-ph/0211140.
2. A. Russell, I. E. Shparlinski. Classical and quantum function reconstruction via character evaluation. Journal of Complexity 20, 404-422, 2004. arXiv:quant-ph/0212016.
3. A. M. Childs, W. van Dam. Quantum algorithms for algebraic problems. Reviews of Modern Physics 82, 1-52, 2010. arXiv:0812.0380.
4. G. Ivanyos, M. Karpinski, M. Santha, N. Saxena, I. E. Shparlinski. Polynomial interpolation and identity testing from high powers over finite fields. Algorithmica 80, 560-575, 2018. arXiv:1502.06631.
5. G. Kuperberg. A subexponential-time quantum algorithm for the dihedral hidden subgroup problem. SIAM Journal on Computing 35(1), 170-188, 2005. arXiv:quant-ph/0302112.
6. G. Kuperberg. Another subexponential-time quantum algorithm for the dihedral hidden subgroup problem. TQC 2013, LIPIcs 22, 20-34. arXiv:1112.3333.
7. D. Khovratovich. Key recovery attacks on the Legendre PRFs within the birthday bound. IACR ePrint 2019/862.
8. W. Beullens, T. Beyne, A. Udovenko, G. Vitto. Cryptanalysis of the Legendre PRF and generalizations. IACR Transactions on Symmetric Cryptology 2020(1), 313-330. IACR ePrint 2019/1357.
9. T. Decker, G. Ivanyos, M. Santha, P. Wocjan. Hidden symmetry subgroup problems. SIAM Journal on Computing 42(5), 1987-2007, 2013. arXiv:1107.2189.
10. O. Regev. A subexponential time algorithm for the dihedral hidden subgroup problem with polynomial space. arXiv:quant-ph/0406151, 2004.
11. P. Bruin. On quantum computation of Kloosterman sums. arXiv:1807.03600, 2018.
12. N. Kaluđerović, T. Kleinjung, D. Kostić. Improved key recovery on the Legendre PRF. ANTS XIV, Open Book Series 4, 2020, doi:10.2140/obs.2020.4.267. IACR ePrint 2020/098.
13. P. Frixons, A. Schrottenloher. Quantum security of the Legendre PRF. Mathematical Cryptology 1(2), 52-69, 2022. IACR ePrint 2021/149.
14. A. M. Childs, L. J. Schulman, U. V. Vazirani. Quantum algorithms for hidden nonlinear structures. FOCS 2007. arXiv:0705.2784.
15. G. Brassard, P. Høyer, A. Tapp. Quantum cryptanalysis of hash and claw-free functions. LATIN 1998, LNCS 1380, 163-169. arXiv:quant-ph/9705002.
16. S. Kopparty. Recovering polynomials over finite fields from noisy character values. arXiv:2601.07137, 2026.
17. R. Lidl, H. Niederreiter. Finite Fields. Encyclopedia of Mathematics and its Applications 20, Cambridge University Press, 2nd edition, 1997.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check proofs, to write the simulation scripts and the Lean formalization, and to draft the text.
