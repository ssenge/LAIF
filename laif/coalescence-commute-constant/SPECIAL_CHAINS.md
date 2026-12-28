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

**Proposition 6.** For vertex-transitive chains τ_2 ≤ T/4.

Proof. Here π is uniform and E_xH_y = E_yH_x = R(x,y)/2. So R/4 is 0 on the diagonal and satisfies the equation of the mean meeting time of two walks elsewhere. The mean meeting time from any x and y is therefore R(x,y)/4 ≤ T/4, and τ_2 is its mean over the pair that is left when the time with two walks begins. ∎

`sim/check_special.py` compares Theorems 3 and 4 and Proposition 5 with exact values in rational arithmetic for small chains.
