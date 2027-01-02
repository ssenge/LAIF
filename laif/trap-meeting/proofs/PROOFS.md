# Meeting before a frozen trap: P(M_good <= M_bad) >= 1/8

## Setting

P is an irreducible transition matrix on a finite set Ω, reversible with respect to its stationary law π.
L = P - I. X, Y are independent continuous-time chains with generators L and λL, where 0 <= λ <= 1, and Z is frozen.
X_0, Y_0, Z are independent with law π. The case λ = 1 is the setting of Conjecture 1.5 of [1]
(λ_X = λ_Y = 1, λ_Z = 0), the only rates that conjecture covers. As in [1],

- M = M_good = inf{t >= 0 : X_t = Y_t}, B = M_bad = inf{t >= 0 : X_t = Z or Y_t = Z};
- time 0 counts for both, so X_0 = Y_0 = Z gives M = B = 0, which lies in {M <= B};
- a first meeting at the site Z at a time > 0 also gives a tie if neither walk hit Z before. Two independent
  walks almost surely never jump together, so one of them was at Z already. Such ties have probability 0.

**Theorem.** For every such P and every λ in [0,1], P(M <= B) >= 1/8.
If Σ_z π(z)² < 3/8, then even P(M < B) >= 1/8.

**Corollary (all rates with a frozen Z).** By scaling time and exchanging X and Y, P(M <= B) >= 1/8 for all
λ_X, λ_Y >= 0 that are not both 0, with λ_Z = 0.

The condition in the strict version cannot be dropped altogether: for two states with π = (1-ε, ε),
M < B forces X_0 = Y_0 ≠ Z, which has probability (1-ε)²ε + ε²(1-ε) -> 0.

## Notation

Fix t > 0. T is exponential with mean t, independent of everything else. τ_z is the hitting time of z by X
(time 0 counts). For m, z in Ω:

- p_m(z) = P_m(τ_z <= T), a_z = P_π(τ_z <= T) = Σ_m π(m) p_m(z) > 0, and ā = Σ_z π(z) a_z;
- q = P(M <= T) = E e^(-M/t).

W = (X,Y) on Ω² has generator 𝓛 = L_x + λ L_y and is reversible with respect to μ = π⊗π. D is the diagonal of Ω².

## Lemma 1 (meeting against hitting). q >= ā.

*Proof.* Let V be the space of functions on Ω² that vanish on D, with the inner product of L²(μ), and let C be the
orthogonal projection onto V (multiplication by 1 off D). Put A_1 = -C L_x C and A_2 = -C L_y C on V. Both are
self-adjoint and >= 0, being compressions of -L_x, -L_y >= 0. Let 1 denote the indicator of the complement of D.

Killing W on D gives P(M > s) = <1, e^(-s(A_1+λA_2)) 1>. For fixed y the functions in V vanish at x = y, so A_1 is
-L_x killed at x = y. Hence P(τ_Z > s) = <1, e^(-sA_1) 1>, where Z ~ π is the second coordinate. The exchange of x and y
preserves μ, D and 1 and turns A_1 into A_2, so also P(τ_Z > s) = <1, e^(-sA_2) 1>.

With κ = 1/t and R(A) = <1, (κ+A)^(-1) 1> we get 1 - q = κ R(A_1+λA_2).
For S > 0, <1, S^(-1) 1> = sup_{g in V} (2<1,g> - <g,Sg>), a supremum of affine functions of S, so R is convex. Since
A_1 + λA_2 = (1/(1+λ)) (1+λ)A_1 + (λ/(1+λ)) (1+λ)A_2,

  1 - q <= κ R((1+λ)A_1) = κ ∫_0^∞ e^(-κs) P(τ_Z > (1+λ)s) ds = 1 - E e^(-τ_Z/((1+λ)t)).

So q >= E e^(-τ_Z/((1+λ)t)) >= E e^(-τ_Z/t) = ā. ∎

## Lemma 2 (few targets are hit, from every start). Σ_z π(z) p_m(z)/a_z = 1 for every m.

*Proof.* Let U(x,z) = E_x ∫_0^T 1(X_s = z) ds. By the strong Markov property and the lack of memory of T,
U(x,z) = P_x(τ_z <= T) U(z,z). Averaging over x ~ π gives tπ(z) = a_z U(z,z). Hence
p_m(z) = U(m,z)/U(z,z) = a_z U(m,z)/(tπ(z)), and Σ_z U(m,z) = E T = t. ∎

## Lemma 3 (weighted collision time)

Let h(w) = P_w(M <= T) on Ω² and φ = h/t - 𝓛h. Then φ = 0 off D, and φ >= 1/t on D: there h = 1 is the maximum
of h, so 𝓛h <= 0. Write φ(m) = φ(m,m). Since h = (1/t - 𝓛)^(-1) φ,

  (i) E_w ∫_0^T φ(W_s) ds = h(w). In particular the value is 1 for w in D.

Starting from μ, where W_s ~ μ for every s, (i) gives

  (ii) q = t Σ_m π(m)² φ(m).

For a fixed z let B_z be M_bad for Z = z, and K_z = ∫_0^T φ(W_s) 1(s < B_z) ds. Then

  (iii) P(M < B_z) >= E K_z.

*Proof of (iii).* K_z is 0 unless M < B_z and M < T, because φ vanishes off D. On that event
K_z <= ∫_M^T φ(W_s) ds, whose conditional expectation given the path up to M and {T > M} is h(W_M) = 1, by the strong
Markov property, the lack of memory of T and (i). ∎

## Lemma 4 (the past of a collision). E K_z >= t Σ_m π(m)² φ(m) (1 - p_m(z))².

*Proof.* E K_z = ∫_0^∞ e^(-s/t) Σ_m π(m)² φ(m) P(s < B_z | W_s = (m,m)) ds. By reversibility and stationarity, given
W_s = (m,m) the path on [0,s] run backwards is W started at (m,m), that is, two independent walks from m with speeds 1
and λ. The event s < B_z says that neither visits z during [0,s], and this does not depend on the direction of time.
With f(s) = P_m(τ_z <= s) the conditional probability is (1-f(s))(1-f(λs)) >= (1-f(s))². Hence

  E K_z >= t Σ_m π(m)² φ(m) E[(1-f(T))²],

and E[(1-f(T))²] >= (1 - E f(T))² = (1-p_m(z))² by Jensen. ∎

## Lemma 5. For every m, Σ_z π(z) (1-p_m(z))² >= 1 - κ_0 √ā, where κ_0 = (4/3)√(2/3).

*Proof.* Write p = p_m(z). Then 1-(1-p)² = 2p - p² = √(p/a_z) √a_z g(p) with g(p) = 2√p - p^(3/2). On [0,1] the
maximum of g is at p = 2/3, and g(2/3) = √(2/3)·(4/3) = κ_0. By Cauchy-Schwarz and Lemma 2,

  Σ_z π(z)(2p - p²) <= κ_0 (Σ_z π(z) p/a_z)^(1/2) (Σ_z π(z) a_z)^(1/2) = κ_0 √ā. ∎

## Proof of the theorem

**Case Σ π(z)² >= 3/8.** P(M <= B) >= P(X_0 = Y_0) = Σ π(z)² >= 3/8, since M = 0 <= B on that event.

**Case Σ π(z)² < 3/8.** Averaging (iii) and Lemma 4 over z ~ π, then using Lemma 5 and (ii), for every t > 0

  P(M < B) >= Σ_z π(z) E K_z >= t Σ_m π(m)² φ(m) (1 - κ_0 √ā) = q (1 - κ_0 √ā).

As a function of t, ā = E e^(-τ_Z/t) is continuous on (0,∞), tends to P(τ_Z = 0) = Σ π(z)² < 3/8 as t -> 0 and to 1 as
t -> ∞. Choose t with ā = 3/8. Then κ_0 √ā = (4/3) √(2/3 · 3/8) = 2/3, and q >= 3/8 by Lemma 1, so
P(M < B) >= (3/8)(1/3) = 1/8. ∎

The value 3/8 is the best choice for this inequality: v²(1 - κ_0 v) is largest at v = 2/(3κ_0), i.e. v² = 3/8.

## One moving walk: the sharp constant 7/16

**Theorem 2.** If λ_X = 1 and λ_Y = λ_Z = 0, then P(M <= B) = (1-s)/2 + Σ_z π(z)³ >= 7/16, where s = Σ_z π(z)². Equality holds exactly for uniform π on
four states. The same is true for λ_X = 0 and λ_Y = 1.

*Proof.* If Y_0 != Z, then X reaches one of these two states first, and exchanging Y_0 and Z, which are independent with law π, shows that the
probability of this event together with M < B is (1-s)/2. If Y_0 = Z, then B = 0, so M <= B only if X_0 = Y_0 = Z, which has probability Σ π(z)³.
By Cauchy-Schwarz s² = (Σ π^(1/2) π^(3/2))² <= Σ π³, with equality only for uniform π. And (1-s)/2 + s² is smallest at s = 1/4, with the value 7/16. ∎

## Outside facts used

Only textbook facts: the strong Markov property; that a stationary reversible chain on [0,s] has the same law
when run backwards; the spectral theorem for self-adjoint matrices; Jensen and Cauchy-Schwarz. No theorem of
another paper is used.

## Numerical check

`sim/check.py` tests Lemmas 1 to 5, the final inequality and the theorem on 1200 random reversible chains with 2 to 7
states, at λ = 1, 0.3 and 0, by exact linear algebra in floating point with tolerance 1e-7. All asserts pass.

## Scope

- The constant 1/8 is not claimed to be optimal. Conjecture 1.5 of [1] has 1/3, and [1] has 1/4 for transitive chains.
- λ_Z > 0 is not covered: Lemma 4 uses that the trap does not move. For λ_X = 1, λ_Y = 0, λ_Z = 1 there is no uniform bound [1, Theorem 1.4].
- Reversibility is needed [1, Remark 1.6]. The state space is finite.

[1] Random walks colliding before getting trapped. Electronic Journal of Probability 21, 2016. arXiv:1506.07845.
