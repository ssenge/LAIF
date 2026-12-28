# The sharp constant for special chains

Setting and notation as in the [README](README.md): Q(x,y) = c(x,y)/π_x, R(x,y) is the commute time, T = t_com = max R, and C is the coalescence time of independent walks started from all n states. For 2 ≤ k ≤ n let τ_k be the mean time during which there are exactly k walks, so EC = τ_2 + ... + τ_n. Since the sum of 1/(k(k-1)) over k = 2, ..., n is 1 - 1/n, bounds τ_k ≤ T/(2k(k-1)) for all k add up to the sharp inequality EC ≤ ½(1 - 1/n)T.

## Theorem 3: birth-death chains

**Theorem 3.** Let the chain have the states 1, ..., n and jumps between neighbours only, with any rates. Put a = E_1 H_n and b = E_n H_1, so a + b = T. Then

&emsp;EC ≤ ab/T ≤ T/4 ≤ ½(1 - 1/n)·T.

The first inequality is strict for n ≥ 3. For n = 2 and π = (½, ½) there is equality everywhere.

Proof. Walks move one at a time and by one step, so they cannot pass each other without meeting. Hence C is the meeting time of the walk X from 1 and the walk Y from n. Before C we have X < Y, so X has not been at n and Y has not been at 1. Let r_j = 1/c(j,j+1), s_i = r_1 + ... + r_(i-1), so s_n = T, F_j = π_1 + ... + π_j, u(x) = E_x H_n and v(y) = E_y H_1. Then

&emsp;u(j) - u(j+1) = F_j r_j, v(j+1) - v(j) = (1 - F_j) r_j, Qu = -1 except at n, Qv = -1 except at 1.

Let m be the state where X and Y meet. Optional stopping at C gives EC = a - E u(m) and EC = b - E v(m).

1. The function v - u has the increments r_j and is -a at 1, so v(m) - u(m) = s_m - a. Taking means, b - a = E s_m - a, that is E s_m = b.
2. The function g(i) = a - u(i) is the sum of F_j r_j over j < i. As a function of s_i it is convex, because its slopes F_j increase. It is 0 at s = 0 and a at s = T. So g(i) ≤ a s_i/T.

Together EC = E g(m) ≤ a E s_m/T = ab/T, and ab ≤ (a+b)²/4. For n ≥ 3 the slopes increase strictly and the walks meet at an inner state with positive probability, so the first inequality is strict. ∎

## Theorem 4: jumps to a state chosen independently of the present one

**Theorem 4.** Let c(x,y) = λπ_xπ_y with λ > 0 and any law π, so that every walk jumps at rate λ to a state with law π. Then for k = 2, ..., n

&emsp;τ_k ≤ n/(λk(k-1)) ≤ T/(2k(k-1)), and so EC ≤ (n-1)/λ ≤ ½(1 - 1/n)·T.

For uniform π there is equality.

Proof. Take λ = 1. A star with resistances 1/π_x between its centre and x has the conductances π_xπ_y between its ends, so R(x,y) = 1/π_x + 1/π_y ≥ 4/(π_x+π_y). The two smallest masses add up to at most 2/n, so T ≥ 2n. This is the second inequality.

Let S_t be the set of occupied states. Each x in S_t jumps at rate 1 to a state with law π, possibly x itself, and P_t(S) is the probability of S_t = S.

*Lemma.* If π_x ≥ π_y, then D(B) = P_t(B+x) - P_t(B+y) ≥ 0 for every t and every set B that contains neither x nor y.

At t = 0 only the full set has positive probability, so D = 0. With jumps from a state to itself counted, both sets are left at rate |B|+1, which gives the term -(|B|+1)D(B) in the derivative of D(B). The rates into B+x minus those into B+y are the sum of these parts:

- from B+v with v outside B, where v jumps to x or to y: (π_x - π_y) Σ_v P_t(B+v) ≥ 0;
- from B-w+v+x and B-w+v+y with w in B and v = w or v outside B+x+y, where v jumps to w: π_w D(B-w+v);
- from B-w+x+y, where y or x jumps to w: π_w P_t(B-w+x+y) for both, difference 0;
- from B+x+z and B+y+z with z outside B+x+y, where z jumps into the rest of the set: (π(B)+π_y) D(B+z) + (π_x-π_y) P_t(B+x+z);
- from B+x+y: (π(B)+π_x) - (π(B)+π_y) ≥ 0 times P_t(B+x+y).

So the derivative of each D(B) is -(|B|+1)D(B) plus a combination of the D with coefficients ≥ 0 plus a term ≥ 0. Hence all D stay ≥ 0, which proves the lemma.

By the lemma ρ_x = P(x ∈ S_t, |S_t| = k) does not decrease when π_x grows. Chebyshev's sum inequality gives

&emsp;E[π(S_t); |S_t| = k] = Σ_x ρ_xπ_x ≥ (1/n) Σ_x ρ_x = (k/n) P(|S_t| = k).

In a set S with k elements two walks merge at rate Σ_(x∈S) (π(S) - π_x) = (k-1)π(S). Exactly one merger ends the time with k walks. So

&emsp;1 = ∫ E[(k-1)π(S_t); |S_t| = k] dt ≥ (k(k-1)/n) τ_k. ∎

## Two bounds for single phases

**Proposition 5.** For every reversible chain τ_n ≤ T/(2n(n-1)): the mean time until the first two walks meet is at most the value in the sharp inequality.

Proof. The first jump is the first merger. So 1/τ_n is the sum of all jump rates, the trace of -Q, which is the sum of its n-1 nonzero eigenvalues l_i. And Σ 1/l_i = ½ Σ_(x,y) π_xπ_yR(x,y) ≤ (T/2)(1 - Σπ_x²) ≤ (T/2)(1 - 1/n). By the Cauchy-Schwarz inequality Σ l_i ≥ (n-1)²/Σ(1/l_i) ≥ 2n(n-1)/T. ∎

Propositions 6 and 8 follow from a known martingale argument, see Section 4 of reference [1] of the [main page](README.md) and the monograph cited there. We include the short proofs.

**Proposition 6.** For vertex-transitive chains τ_2 ≤ T/4.

Proof. Here π is uniform and E_xH_y = E_yH_x = R(x,y)/2. So R/4 is 0 on the diagonal and satisfies the equation of the mean meeting time of two walks elsewhere. The mean meeting time from any x and y is therefore R(x,y)/4 ≤ T/4, and τ_2 is its mean over the pair that is left when the time with two walks begins. ∎

## Theorem 7: equal masses and product conductances

**Theorem 7.** Let π be uniform and c(x,y) = λ a_x a_y for x ≠ y, with λ > 0 and any numbers a_x > 0. Then

&emsp;EC ≤ ½(1 - 1/n)·T and τ_2 ≤ T/4.

For n ≥ 3 there is equality in the first inequality if and only if all a_x are equal. Both inequalities also hold for star graphs with any conductances on the edges and equal masses at all n vertices, the centre included.

Proof. Multiplying λ by a constant divides all times by it, so take λ = 1 and Σ a_x = 1. Put b_x = 1/a_x and number the states so that b_1 ≥ b_2 ≥ ... ≥ b_n. A star with resistances b_x between its centre and x has the conductances a_xa_y between its ends, so R(x,y) = b_x + b_y and T = b_1 + b_2.

For 2 ≤ k ≤ n let *phase k* be the time with exactly k walks. Let S_k be the set of occupied states at its start and X_k the state at which the merger happens that ends it. Put s_k(x) = P(x ∈ S_k), z_k(x) = P(X_k = x) and s_1 = z_2; so s_n = 1. Let v_k(x) be n times the mean time in phase k during which x is occupied, so Σ_x v_k(x) = nkτ_k.

1. *Balance.* During phase k every walk moves with the generator Q, and at the end the state X_k holds two walks. So (Lv_k)(x) = s_k(x) - s_(k-1)(x) - z_k(x). For the present conductances (Lv_k)(x) = a_x(v_k(x) - m_k) with m_k = Σ_y a_yv_k(y). Hence v_k(x) = m_k + b_x(s_k(x) - s_(k-1)(x) - z_k(x)).
2. *Mergers.* A walk at y jumps to x at rate n a_xa_y. So b_xz_k(x) is the mean of the integral over phase k of the sum of n a_y over the occupied y ≠ x, taken while x is occupied. Summing over x gives Σ_x b_xz_k(x) = (k-1)m_k.
3. Averaging the formula of step 1 over x, dividing by k and inserting step 2:

&emsp;τ_k = Σ_x b_x [ z_k(x)(1/(k(k-1)) - 1/(nk)) + (s_k(x) - s_(k-1)(x))/(nk) ].

4. Sum over k = 2, ..., n and collect the s_k. This gives EC = Σ_x b_xw_x with

&emsp;w_x = (½ - 1/n) z_2(x) + Σ_(k=3..n) (n-k+1)/(nk(k-1)) · z_k(x) + 1/n² + (1/n) Σ_(k=2..n-1) s_k(x)/(k(k+1)).

All terms are ≥ 0, so w_x ≥ 1/n² > 0. Since Σ_x z_k(x) = 1 and Σ_x (s_k(x) - s_(k-1)(x)) = 1, step 3 gives Σ_x w_x = Σ_k 1/(k(k-1)) = 1 - 1/n.
5. *z_k(1) ≤ 1/k.* In a set S of k occupied states with sum A = Σ_(x∈S) a_x, mergers at x ∈ S happen at rate n a_x(A - a_x). If 1 ∈ S, then a_1 ≤ a_x ≤ A - a_1 for the other x ∈ S, so a_x(A - a_x) ≥ a_1(A - a_1). So the rate at 1 is at most 1/k of the rate of all mergers, at every time of phase k.
6. With s_k(1) ≤ 1 the last two terms of w_1 are at most 1/n² + (1/n)(½ - 1/n) = 1/(2n). So w_1 ≤ ¼ + Σ_(k=3..n) (n-k+1)/(nk²(k-1)). This is ¼ for n = 2, ¼ + 1/54 < 1/3 for n = 3, and for n ≥ 4 it is less than ¼ + Σ_(k≥3) 1/(k²(k-1)) = 2 - π²/6 < 0.3551 < 3/8 (here π = 3.14159...). In all cases w_1 ≤ ½(1 - 1/n), with strict inequality for n ≥ 3.
7. Since b_x ≤ b_2 for x ≠ 1,

&emsp;EC ≤ w_1b_1 + (1 - 1/n - w_1)b_2 ≤ ½(1 - 1/n)(b_1 + b_2) = ½(1 - 1/n)·T.

Equality for n ≥ 3 forces b_1 = b_2 in the second step and b_x = b_2 for all x ≠ 1 in the first one. If all b_x are equal, both steps are equalities.

For k = 2, step 3 reads 2τ_2 = Σ_x b_xu_x with u_x = (1 - 2/n)z_2(x) + s_2(x)/n ≥ 0. Here Σ_x u_x = 1 and u_1 ≤ ½(1 - 2/n) + 1/n = ½, so 2τ_2 ≤ ½(b_1 + b_2) = T/2.

*Star graphs.* Here the centre is itself one of the n states; call it 0. Take the product conductances with a_0 → ∞ and λ = 1/a_0. Then c(0,x) = a_x is fixed and c(x,y) → 0 for the other pairs. EC, τ_2 and T are continuous in the conductances as long as the limit graph is connected, so both inequalities pass to the limit. For n ≥ 3 the first one stays strict: w_x ≥ 1/n² holds in the limit too, and the centre has b_0 = 0 < b_2. ∎

**Proposition 8.** Let the mean hitting time E_πH_x of x from the stationary law be the same for all x. Then τ_2 = ¼·E R(Y,Z) ≤ T/4, where Y, Z are the two states occupied when the time with two walks begins.

Proof. Let G(x,y) = E_πH_y - E_xH_y. For every y, Σ_x π_xG(x,y) = 0 and LG(·,y) = δ_y - π, because LE_xH_y = π_x for x ≠ y and the values of Lf add up to 0. Since L is symmetric, G(y,x) = Σ_z G(z,x)(LG(·,y))(z) = Σ_z G(z,y)(LG(·,x))(z) = G(x,y). Moreover G(x,x) = g, the common value of E_πH_x. So R(x,y) = G(x,x) + G(y,y) - 2G(x,y) = 2g - 2G(x,y). For x ≠ y the generator applied to x ↦ G(x,y) gives 1, because it gives -1 for E_xH_y. Let X_t and Y_t be the two walks at time t after the time with two walks begins, so (X_0,Y_0) = (Y,Z). Both walks contribute 1 to the drift, so G(X_t,Y_t) - 2t is a martingale until they meet, and at the meeting G = g. The mean meeting time is finite and G is bounded, so optional stopping applies. So 2τ_2 = g - E G(Y,Z) = ½·E R(Y,Z). ∎

Proposition 6 is the special case of vertex-transitive chains.

`sim/check_special.py` compares Theorems 3, 4 and 7 and Proposition 5 with exact values in rational arithmetic for small chains.
