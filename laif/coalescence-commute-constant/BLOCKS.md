# Equal blocks with the smaller rate inside: EC ≤ K

This page continues [`TRANSITIVE.md`](TRANSITIVE.md) and uses its setting: a network with n states and symmetric jump rates, the uniform stationary law, walks from all states, the coalescence time C, the largest commute time T, and K, half the mean commute time of two independent uniform states, so that K ≤ ½(1 - 1/n)·T. The formula numbers (T1), (T4) and (T5) refer to (1), (4) and (5) there.

## 1. Result

**Theorem B.** Let V consist of b ≥ 2 blocks of m ≥ 1 states each, with one rate α between states of the same block and one rate β between states of different blocks, where 0 ≤ α ≤ β and β > 0. Then EC ≤ K, and so EC ≤ ½(1 - 1/n)·T. If α < β, b ≥ 3 and m ≥ 2, then EC < K.

For α = 0 these are all complete multipartite graphs with equal parts.

The theorem follows from a bound for each number of walks. Let τ_j be the mean time with exactly j walks, S_j the set of occupied states when this time begins, and h(S) = E_πT_S the mean hitting time of S from the uniform law. In the setting of Theorem B

&emsp;τ_j ≤ E h(S_(j-1)) - E h(S_j) for j = 2, ..., n. (1)

Since h(V) = 0 and h({x}) = K, the sum over j is EC ≤ K.

For b = 2 the proof is in `TRANSITIVE.md`, with the program `sim/transitive/blocks.py`. For b ≥ 3 two inequalities have to be excluded from becoming equalities. The first (Section 4) is done by hand for b ≥ 5. For b = 3 and b = 4, and for the second inequality (Section 5), the proof uses polynomials with positive coefficients, checked in exact arithmetic by `sim/transitive/block_ratio.py`.

## 2. Reduction to a two-sided bound

For b = 2 both EC ≤ K and (1) follow from Section 3.3 of `TRANSITIVE.md`, because (T4) makes every term of (T1) nonnegative. For α = β all terms of (T1) are 0, and for m = 1 the rate α does not occur. So let b ≥ 3, m ≥ 2, β = 1 and α = 1 - γ with 0 < γ ≤ 1. In the notation of `TRANSITIVE.md` this is g = -γ. For 0 ≤ s ≤ m let

&emsp;D_s = n - γs > 0, A = D_m, κ = γm/n ≤ 1/b, so A/n = 1 - κ.

An *occupancy* is a vector v of the numbers of occupied states in the blocks, and |v| is the sum of its entries. As there, m(S) is the mean total time with S_t = S, W(v) = Π_iΠ_(0≤s<v_i) 1/D_s, and H(v) = m(S)/W(v) for a set S with occupancy v. We also use Q(v) = H(v)/W(v).

**Theorem 1.** Let v be an occupancy and i, l two blocks with a = v_i < c = v_l < m. Then

- (M) H(v+e_l) > H(v+e_i),
- (U) D_c H(v+e_l) < D_a H(v+e_i), that is, Q(v+e_l) < Q(v+e_i).

(M) is (T4) with strict inequality. So every term of (T1) is ≥ 0. The part of (T1) with |U| = j - 1 is E h(S_(j-1)) - E h(S_j) - τ_j by its derivation, which gives (1) and EC ≤ K. For the strict inequality take v = (0,1,1,0,...,0) and the first two blocks. There ω_U takes two different values by (3) of `TRANSITIVE.md`, since σD_0D_1 = 2n > n, and (M) is strict. So this term of (T1) is positive.

It remains to prove Theorem 1. In it there are at least 3 free states, since a ≤ m - 2 and c ≤ m - 1. So |v| ≤ n - 3.

## 3. Preparations

**Three identities.** Let s(x) = x/D_x, d(x) = xD_(x-1), p(x) = (m-x)/D_x, and φ(x) = (m-x)(j-γx)/D_x with j = |k|. For an occupancy k let σ(k) = Σ_x s(k_x) and Δ(k) = Σ_x d(k_x), with sums over the blocks x. Then p(x) = m/n - (A/n)s(x), and

- (a) 1 - Σ_x p(k_x) = (A/n)σ(k),
- (b) Σ_x φ(k_x) = (n-j)(A/n)σ(k), because j - γx = D_x - (n-j),
- (c) D(k) - Σ_(x≠y) d(k_x)p(k_y) = (A/n)σ(k)(Δ(k) - n) =: N_0(k),

where D(k) is the rate in (T5). For (c) write D(k) = Σ_x k_x[Σ_(y≠x)(m-k_y) + j - 1 - γ(k_x-1)]. The bracket is D_(k_x-1) - 1 - (m-k_x). By (a), subtracting D_(k_x-1)Σ_(y≠x)p(k_y) from it leaves (A/n)[D_(k_x-1)σ(k) - n/D_(k_x)]. Multiplying by k_x and summing gives (c).

**The equations.** For 2 ≤ j = |k| < n, (T5) is

&emsp;D(k)H(k) = Σ_(x≠y) d(k_x)p(k_y)H(k-e_x+e_y) + Σ_x φ(k_x)H(k+e_x). (2)

With P(x) = p(x)/D_x, z(x) = xD_(x-1)² and F(x) = φ(x)/D_x it becomes

&emsp;D(k)Q(k) = Σ_(x≠y) z(k_x)P(k_y)Q(k-e_x+e_y) + Σ_x F(k_x)Q(k+e_x). (3)

**Consequences of Theorem 1.** Let R(s,t) = D_s/D_t if t ≥ s and R(s,t) = 1 if t < s, and r(s,t) = 1/R(s,t). On this page R has only this meaning. If (M) and (U) hold with ≥ and ≤ for occupancies with |v| = j - 1, then for every u with |u| = j - 1 and all blocks x, y with entries s = u_x < m and t = u_y < m

&emsp;H(u+e_y) ≤ R(s,t)H(u+e_x), Q(u+e_y) ≥ r(s,t)Q(u+e_x). (4)

**Second differences.** For a function f let δf = f(a+1) + f(c) - f(a) - f(c+1). Then δf ≥ 0 if f is concave. We need

- B := δp = (A/n)(σ(v+e_l) - σ(v+e_i)) = γ(c-a)A(D_a+D_(c+1))/(D_aD_(a+1)D_cD_(c+1)) > 0,
- δd = 2γ(c-a),
- δz = γ(c-a)(4n - 3γ(a+c) + γ) > 0,
- δP ≥ 0, because P is concave where D_x ≤ 3A, and D_x ≤ n ≤ 3A by κ ≤ 1/3,
- δφ = -(n-j)B and δF = B - (n-j)δP, because φ(x) = m - x - (n-j)p(x).

**Induction.** We prove Theorem 1 for |v| = j - 1 by induction, downwards in j and for all γ in (0,1] together. For j ≥ n - 1 there is no pair to consider, and (4) holds by symmetry. Let 2 ≤ j ≤ n - 2, and suppose the claim holds for j + 1 and all γ.

*Small γ.* For j ≥ 2 walks Δ(k) ≥ jA ≥ 4n/3 > n, as D_(k_x-1) ≥ A and κ ≤ 1/3. So N_0(k) > 0 in (c), and the linear system (2) for H on this level is strictly diagonally dominant. It determines H from the values on the next level. So H is a rational function of γ, regular and positive on [0,1]. At γ = 0 it depends only on the level. Put, for γ → 0,

&emsp;H(k) = q_j(1 + γ(f_j + (θ_j/n)Σ_x k_x(k_x-1)/2) + O(γ²)).

Inserting this in (2) and comparing the terms of order 0 and 1 gives (n-j)q_(j+1) = n(j-1)q_j and

&emsp;θ_j[j(j-1) + 2(n-1)] = 2j + θ_(j+1) j(j-1)(1 - 2/(n-j)), 2 ≤ j ≤ n - 2,

where the last term is 0 for j = n - 2. By induction 0 < θ_j < 1. Now H(v+e_l)/H(v+e_i) = 1 + γθ_j(c-a)/n + O(γ²) and D_a/D_c = 1 + γ(c-a)/n + O(γ²). So (M) and (U) hold for all small γ > 0.

*First failure.* If (M) or (U) fails on this level for some γ in (0,1], there is a smallest such γ, because these are finitely many strict inequalities between continuous functions. For this γ all inequalities on the level hold with ≥ and ≤, so (4) holds, and at least one of them is an equality. Sections 4 and 5 show that no equality is possible. This proves Theorem 1.

In both sections k = v+e_i, k' = v+e_l, the letter o runs through the other blocks, and x = v_o. The difference of the equations for k and k' has the parts listed in Section 3.2 of `TRANSITIVE.md`.

## 4. Equality in (M) is impossible

Let H(k) = H(k') = η and H_+ = H(v+e_i+e_l). In the difference of (2) for k and k' we use (4) on the levels j and j + 1:

- jumps between other blocks, and the terms H(k+e_o) - H(k'+e_o), contribute at most 0;
- H(a+2,c-1) ≤ η, with equality by symmetry for c = a+1, η ≤ H(a-1,c+2) and H(a+2,c) ≤ H_+ ≤ H(a,c+2);
- H(v-e_o+e_i+e_l) ≤ R(x-1,a)η and H(v+e_o) ≤ R(c,x)η.

Here H(y,y') is H at the occupancy with entries y and y' in the blocks i and l and those of v elsewhere. The result is

&emsp;0 ≤ up·η - (n-j)B·H_+, (5)

&emsp;up = D(k') - D(k) + d(a+1)p(c) + d(c)p(a+1) - d(a)p(c+1) - d(c+1)p(a) + Σ_o [d(x)B·R(x-1,a) + 2γ(c-a)p(x)R(c,x)].

We bound H_+ from below by (2) for k. There H(k+e_o) ≤ R(c,x)H_+ and H(a+2,c) ≤ H_+, so

&emsp;H_+ ≥ ηN/Z, Z = φ(a+1) + φ(c) + Σ_o φ(x)R(c,x), (6)

&emsp;N = D(k) - Σ_(x≠y) d(k_x)p(k_y)R*(x,y). (7)

Here R*(x,y) is an upper bound for H(k-e_x+e_y)/H(k): it is 1 if {x,y} = {i,l}, R(k_x-1,a) if x is another block and y = l, R(c,k_y) if x = i and y is another block, and R(k_x-1,k_y) otherwise. By (5) and (6) it is enough to show

&emsp;(n-j)B·N > up·Z, (8)

or up < 0.

**b = 3 and b = 4.** We divide the possible occupancies of the other blocks by their position: at most a, equal to a+1 < c, between a+2 and c-1, equal to c, or at least c+1; for two other blocks also by whether they are equal. The cases c = a+1 and c ≥ a+2 are separate. In each of these regions all R in (8) are fixed rational functions. The occupancies and m are sums of variables ≥ 0, and γ = 1/(1+χ) with χ ≥ 0 (h in the program). In all 8 regions for b = 3 and all 26 regions for b = 4 the difference of the two sides of (8) is a quotient of polynomials with only positive coefficients and positive constant terms (`block_ratio.py`, parts M3 and M4). So (8) holds.

**b ≥ 5.** Then κ ≤ 1/5. Let σ = σ(k), σ' = σ(k'), Δ = Δ(k), u_x = D_x/n, ε = γ/n and ρ = j/n. We may replace each R* in (7) by the larger number R(k_x-1,k_y), as R(s,t) does not decrease in t, does not increase in s, and R ≥ 1.

*The case without the factors R.* If all R were 1, then up would be up_0 = N_0(k') - N_0(k) and N/Z would be N_0(k)/Z_0 = (Δ-n)/(n-j) with Z_0 = (n-j)(A/n)σ, by (b) and (c). Since Δ(k') = Δ - 2γ(c-a) and B = (A/n)(σ'-σ),

&emsp;(n-j)B·N_0(k)/Z_0 - up_0 = B(Δ-n) - up_0 = 2γ(c-a)(1-κ)σ'. (9)

*The corrections.* For t ≥ s we have R(s,t) - 1 = γ(t-s)/D_t. Let ν = B/(γ(c-a)) = (1-κ)b_0/n² with b_0 = (u_a+u_(c+1))/(u_au_(a+1)u_cu_(c+1)). Define

- t_1 = ν Σ_(o: 1≤x≤a) d(x)γ(a-x+1)/D_a and t_2 = 2Σ_(o: x>c) p(x)γ(x-c)/D_x,
- L = Σ d(k_x)p(k_y)γ(k_y-k_x+1)/D_(k_y) over all blocks x ≠ y with k_y ≥ k_x ≥ 1, and t_3 = νL/((1-κ)σ),
- Z_1 = Σ_(o: x>c) φ(x)γ(x-c)/D_x and t_4 = ν·max(Δ-n,0)·Z_1/((n-j)(1-κ)σ).

Then up = up_0 + γ(c-a)(t_1+t_2), N ≥ N_0(k) - L and Z = Z_0 + Z_1. We claim that

&emsp;t_1 + t_2 + t_3 + t_4 < 2(1-κ)σ' (10)

is enough. If N_0(k) ≥ L, then N/Z ≥ (N_0(k) - L - N_0(k)Z_1/Z_0)/Z_0, and with (9) this gives (8). If N_0(k) < L, then B(Δ-n) < γ(c-a)t_3, so (9) and (10) give up < 0.

*Proof of (10).* Let w_x = s(k_x)/σ, so these weights add up to 1. Let w_- be the weight of the other blocks with 1 ≤ x ≤ a, w_+ the weight of those with x > c, and w_1 the weight of all blocks with k_x = 1. Let G(x) = γ(m-x)/D_x = (κ-εx)/(1-εx). This function is at most κ, decreasing and concave.

1. As d(x) ≤ n²s(x) and εa/u_a ≤ κ/(1-κ), we get t_1 ≤ b_0κw_-σ.
2. Since d(k_x) = n²σw_xu_(k_x)u_(k_x-1), t_3 ≤ b_0σ Σ w_xw_yG(k_y)(k_y-k_x+1)/k_y. For k_y > k_x the last factor is at most 1. For k_x = k_y ≥ 2 the two orders of x and y together give at most 1, and for k_x = k_y = 1 they give 2. So t_3 ≤ b_0κσ(1+w_1²)/2.
3. t_2 = 2σ Σ_(o: x>c) w_oG(x)(1-c/x). The weight s(x) increases and G decreases in x. So by Chebyshev's sum inequality the weighted mean of G over the blocks with x > c is at most their plain mean, which is at most the plain mean over all blocks, as the entries of the others are at most c. By concavity this is at most G(j/b) = κ(1-ρ)/(1-κρ). So t_2 ≤ 2κw_+σ(1-ρ)/(1-κρ).
4. Similarly t_4 = b_0·(max(Δ-n,0)/(n²σ))·σ Σ_(o: x>c) w_oG(x)(1-c/x)(j-γx)/(n-j). Here Δ ≤ n²σ, j - γx ≤ ρD_x, and G(x)u_x = κ - εx has a weighted mean of at most κ(1-ρ), as in step 3. So t_4 ≤ b_0(1-c/m)κρw_+σ.
5. As a ≤ c - 1, b_0 ≤ (1/u_(c-1) + 1/u_(c+1))/u_c² = 2/(u_c(u_c²-ε²)). With u_c = 1 - εc and ε ≤ εc this denominator is at least (1-εc)(1-2εc) ≥ 1 - 3εc ≥ 1 - c/m, because εc = κc/m and κ ≤ 1/3. So t_4 ≤ 2κρw_+σ. Since (1-ρ)/(1-κρ) + ρ = 1 + κρ(1-ρ)/(1-κρ) ≤ 1 + κ/(4(1-κ)) ≤ 1.0625 and b_0 ≥ 2, we get t_2 + t_4 ≤ 1.0625·b_0κw_+σ.

Together the sum in (10) is at most b_0κσ[w_- + 1.0625w_+ + (1+w_1²)/2]. The bracket is convex, and w_- + w_+ ≤ 1 and w_1 + w_+ ≤ 1. So its maximum is attained at a vertex of this region; it is 2, at w_- = w_1 = 1 and w_+ = 0. As c ≤ m - 1, u_c ≥ 1 - κ + ε, so u_c² - ε² ≥ (1-κ)² and b_0 ≤ 2/(1-κ)³. Hence the sum is at most 4κσ/(1-κ)³. This is less than 2(1-κ)σ, because 2κ < (1-κ)⁴ for κ ≤ 1/5: at κ = 1/5 the two sides are 0.4 and 0.4096. Finally σ ≤ σ', as B > 0. ∎

## 5. Equality in (U) is impossible

Let Q(k) = Q(k') = q > 0 and Q_+ = Q(v+e_i+e_l). Now (4) gives the opposite signs in the difference of (3) for k and k': Q(a+2,c-1) ≥ q (with equality by symmetry for c = a+1), q ≥ Q(a-1,c+2), Q(a+2,c) ≥ Q_+ ≥ Q(a,c+2), Q(v-e_o+e_i+e_l) ≥ r(x-1,a)q and Q(v+e_o) ≥ r(c,x)q. So

&emsp;0 ≥ base·q + δF·Q_+, (11)

&emsp;base = D(k') - D(k) + z(a+1)P(c) + z(c)P(a+1) - z(a)P(c+1) - z(c+1)P(a) + Σ_o [z(x)r(x-1,a)δP + P(x)r(c,x)δz].

This is impossible if base > 0 and base + δF·Y > 0 for some upper bound Y of Q_+/q: for δF ≥ 0 the first condition is enough, and for δF < 0 the second.

### 5.1 b = 3

By (3) for k and (4), Y = N'/Z' is such a bound, with Z' = F(a+1) + F(c) + Σ_o F(x)r(c,x) and N' = D(k) - Σ_(x≠y) z(k_x)P(k_y)/R*(x,y). In the 8 regions of Section 4 for b = 3, base and base·Z' + δF·N' are quotients of polynomials with only positive coefficients and positive constant terms (`block_ratio.py`, part U3).

### 5.2 b ≥ 4

We replace both quantities by bounds that contain only n, m, a, c, j and γ. Let X = j - a - c - 1, the sum of the entries x of the other blocks, so 0 ≤ X ≤ n - 2m. The capital P is the function of Section 3. We have P(x)r(c,x) ≥ (m-x)/n² and z(x)r(x-1,a) ≥ xD_(m-1)². So base ≥ base_0 with

&emsp;base_0 = D(k') - D(k) + z(a+1)P(c) + z(c)P(a+1) - z(a)P(c+1) - z(c+1)P(a) + (n-2m-X)δz/n² + X·D_(m-1)²δP.

For the bound Y we go back to H. By (4) H(k-e_x+e_y) is at least H(k) if k_y ≥ k_x - 1, and at least H(k)D_(k_x-1)/D_(k_y) otherwise. So by (2) and (c)

&emsp;Σ_x φ(k_x)H(k+e_x) ≤ H(k)[N_0(k) + L'], L' = Σ d(k_x)p(k_y)γ(k_x-1-k_y)/D_(k_y), over x ≠ y with k_y < k_x - 1.

Let ξ = k_x - 1 ≥ y = k_y. As 2εξ ≤ 2κ ≤ 1, ξ - y ≤ ξ(1-2εy) ≤ ξ(1-εy)², so (ξ-y)/D_y² ≤ ξ/n². With Σ_(y≠x)(m-k_y) ≤ n - j this gives

&emsp;L' ≤ ((n-j)/n²) Σ_x d(k_x)γ(k_x-1) = n(n-j) Σ_x s(k_x)μ(k_x-1) ≤ n(n-j)σ(k)μ_*, μ(y) = εy(1-εy)(1-ε(y+1)),

where μ_* is the maximum of μ(k_x-1) over the blocks with k_x ≥ 1. For κ ≤ 1/4 the function μ increases for 0 ≤ y ≤ m - 1. So μ_* ≤ μ(min(m,j)-1), and from now on μ_* denotes this value.

By (4) H_+ = H(k+e_l) ≤ H(k+e_x)·n/D_c for every block x with k_x < m, and φ(m) = 0. So by (b), (c) and Δ(k) ≤ nj

&emsp;(n-j)H_+ ≤ (n³/D_c)·Y_0·H(k), Y_0 = (j-1)/n + (1-j/n)μ_*/(1-κ).

Since Q_+/q = D_cH_+/H(k), we get Q_+/q ≤ n³Y_0/(n-j). As -δF = (n-j)δP - B, it is enough that

&emsp;base_0 > 0 and base_0 - n³[δP - B/(n-j)]Y_0 > 0 (12)

for all integers 0 ≤ a < c < m, all real n ≥ 4m, all real j with a+c+1 ≤ j ≤ n-2m+a+c+1, and all γ in (0,1]. For this we write n = 4m + ζ with ζ ≥ 0 and distinguish four cases: j ≤ m; a+c+1 ≤ m ≤ j; a+c+1 ≥ m; and the largest value of j, which the parametrization of the second and third case leaves out. In each case the two quantities in (12), the second one multiplied by n - j > 0, are quotients of polynomials with only positive coefficients and positive constant terms (`block_ratio.py`, part U). This completes the proof of Theorem 1 and of Theorem B. ∎

## 6. Files and scope

`sim/transitive/block_ratio.py` computes the certificates of Sections 4 and 5 with integer polynomials (sympy): part M3 (8 regions), M4 (26 regions), U3 (8 regions) and U (4 cases for j).

The proof is not formalized. For α > β the inequality EC ≤ K is proved for b = 2 and for m = 2 in [`TRANSITIVE.md`](TRANSITIVE.md), and it is open for b, m ≥ 3.
