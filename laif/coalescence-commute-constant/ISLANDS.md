# Many weakly joined copies of a vertex-transitive network

This page continues [`CLUSTER.md`](CLUSTER.md) and uses its setting: C is the coalescence time of walks from all states of a vertex-transitive network with n states, T is the largest commute time, K is half the mean commute time of two independent uniform states, and B_t is the cluster of one opinion in the voter model, started from one state.

## 1. Results

Let p be the rates of a vertex-transitive network on a set U of m ≥ 2 states. It need not be connected, but p ≠ 0. Take b disjoint copies of it, the *islands*, and add the rate 1/n between every two states, where n = bm.

Let o be a state of U. Consider independent walks on U with the rates p, each of them killed at rate 1. Let r(y,z) be the probability that the walks from y and z meet before one of them is killed, and r_3(y,z,w) the probability that the walks from y, z and w all coalesce before a kill, where walks that have met move and are killed together. Put

&emsp;R = Σ_z r(o,z), ϱ = Σ_z r(o,z)², I = 2R(R-ϱ) - Σ_(z,w) (1-r(o,z))r_3(o,z,w).

**Theorem 1.** For fixed p and b → ∞

&emsp;K - EC = (I/(2R²))·ln n + O(1), and I > 0.

So there is b_0(p) such that EC < K, and hence EC < ½(1 - 1/n)·T, for all b ≥ b_0(p).

**Corollary 2 (blocks).** Consider b blocks of m ≥ 2 states with the rate 1 + g between states of the same block and 1 between states of different blocks. For all 0 < δ < δ' there is b_0(m,δ,δ') such that EC < K whenever δ ≤ g/n ≤ δ' and b ≥ b_0.

The inequality I > 0 is a statement on three killed walks and holds for every vertex-transitive network with p ≠ 0.

**Theorem 3.** For all rates p ≠ 0 of a vertex-transitive network on a finite set

&emsp;Σ_(z,w) (1-r(o,z))r_3(o,z,w) < 2R Σ_z r(o,z)(1-r(o,z)).

## 2. Preparations

Let L be the generator of one walk on U without killing. As usual a function of two states is also read as a matrix, and Id is the identity. Let G = (1-L)⁻¹. The matrix G/G(o,o) is 1 on the diagonal. Off the diagonal it is reproduced by L in each of its two arguments, so it solves the equations (L_1+L_2)r = 2r that determine r. As Σ_z G(o,z) = 1, we get R = 1/G(o,o) and r = RG. So

&emsp;(1-L)r = R·Id. (1)

Let β = (r-Id)/2. This is 0 on the diagonal, and by (1) (2-2L)β = p off the diagonal. Let β̄ = Σ_z β(o,z) = (R-1)/2. Moreover r_3 = r if two of the three arguments agree, and (L_1+L_2+L_3)r_3 = 3r_3 for three different arguments, where L_i acts on the i-th argument.

For the cluster let k = |B|, cut(B) the total rate between B and its complement, and 𝓛 the generator of B_t. By Section 2 of `CLUSTER.md`, k goes up and down at the same rate cut(B), and

&emsp;E∫1{|B_t| = k}cut(B_t)dt = (n-k)/n for 1 ≤ k ≤ n - 1. (2)

**Lemma 1.** Let Ψ(B) be the sum of β(y,z) over the pairs y in B, z not in B of the same island. Then 𝓛Ψ = -cut(B) + R·k(n-k)/n.

Proof. Let e(B) be the sum of p(y,z) over the same pairs, so cut(B) = k(n-k)/n + e(B). Two states never change at the same time. The rates p act on 1{y ∈ B, z ∉ B} like the two walks, which contributes the sum of 2Lβ = 2β - p, that is 2Ψ - e. The rates 1/n act on this indicator as -2·1{y ∈ B, z ∉ B} + (k/n)1{z ∉ B} + ((n-k)/n)1{y ∈ B}, which contributes -2Ψ + 2β̄k(n-k)/n. The sum is -e + (R-1)k(n-k)/n. ∎

From now on constants and O(1) may depend on p and m but not on b. Let A be the complement of B, j = |A| and x = j/n. By (2) E∫1{|A_t| = j}cut dt = j/n. Let q(A) be the sum of β(y,z) over all ordered pairs of states of A in the same island. So Ψ = β̄j - q and 0 ≤ q ≤ β̄j. If a state y joins or leaves A, then q changes by 2β(y,A), where β(y,A) is the sum of β(y,z) over the z in A of the same island.

**Lemma 2.** Let a be 1 or 2, let F be a function of A with |F| ≤ cj^a, F(∅) = 0, and changes of at most cj^(a-1) per step, and let φ(j) = n/j^(a+1). Then E∫_(j≥2) φ(j)𝓛F dt is bounded in absolute value by a constant that depends only on c, p and m. For a = 1 the same holds for φ(j) = max(n/j² - 4/n, 0).

Proof. Put φF = 0 for A = ∅. The integral of 𝓛(φF) is a difference of boundary values, which are bounded at j = n - 1, at j = n and at A = ∅. The difference 𝓛(φF) - φ𝓛F is the sum over all steps of the rate times (φ' - φ)F', where the dash marks the values after the step. As steps up and down have the same total rate, for j ≥ 2 its absolute value is at most a constant times cut·[j^a|φ(j+1) - 2φ(j) + φ(j-1)| + j^(a-1)(|φ(j+1)-φ(j)| + |φ(j-1)-φ(j)|)], and so at most a constant times n·cut/j³. By (2) its integral is at most a constant times Σ 1/j². The level j = 1 contributes O(1) by (2). For the second φ the kink at n/2 adds a second difference of order 1/n², which contributes O(1) as well. ∎

## 3. Reduction to one island

**Step 1.** By Theorem A of `CLUSTER.md`, D := K - EC is the mean of ∫w dt with w = k(n-2k)/n = v·k(n-k)/n, where v = (n-2k)/(n-k) = 2 - n/j. By Lemma 1 Rw = v·cut + v𝓛Ψ, and by (2) the mean of ∫v·cut dt is Σ_k (n-2k)/n = 0. So RD = E∫v𝓛Ψdt. We move 𝓛 to v as in Lemma 2. Here v(j+1) - v(j) = n/(j(j+1)) and v(j-1) - v(j) = -n/(j(j-1)). The part β̄j' of Ψ' cancels between the steps up and down. So

&emsp;RD = O(1) + E∫_(j≥2) (n/j)[Σ_up rate·q'/(j+1) - Σ_down rate·q'/(j-1)]dt

&emsp;&emsp; = O(1) + E∫_(j≥2) (n/j²)[Σ_up rate·|q'-q| + Σ_down rate·|q'-q| - 2q·cut/j]dt.

The replacement of j ± 1 by j costs at most a constant times n·cut/j³, whose integral is O(1).

**Step 2.** The difference of the two sums is 𝓛q. The second one is the sum over y in A of [(1-x) + p(y,A^c)]·2β(y,A), that is 2(1-x)q + 2Q, where p(y,A^c) is the rate p from y to states outside A and Q = Σ_(y∈A) p(y,A^c)β(y,A). As j has no drift, Lemma 1 gives cut = Rj(1-x) + 𝓛q. So the bracket is

&emsp;4Q - 2(R-2)(1-x)q + 𝓛q - (2/j)q𝓛q.

Lemma 2 with a = 1 removes 𝓛q. For the last term, 2q𝓛q = 𝓛(q²) - Γ, where Γ ≥ 0 is the sum of rate·(q'-q)², at most a constant times cut. Lemma 2 with a = 2 and (2) remove both parts. So

&emsp;RD = O(1) + E∫(n/j²)[4Q - 2(R-2)(1-x)q]dt. (3)

This bracket is at most a constant times cut. By (2) we may therefore replace n/j² by φ(j) = max(n/j² - 4/n, 0), which is 0 for j ≥ n/2. For j ≤ n/2 we have cut ≥ j(1-x) ≥ j/2, so the mean time with 1 ≤ j ≤ n/2 is at most 1. Terms of order xj may then be dropped, since φ(j)xj ≤ 1. In particular (1-x)q may be replaced by q.

**Step 3.** Let Φ = 4Q - 2(R-2)q. It is a sum over the islands of f(S), where S is the part of A in the island and |f(S)| ≤ c|S|. Let 𝓛_0 be the generator of the following process on subsets S of one island: y joins at rate p(y,S) and leaves at rate 1 + p(y,S^c). Then 𝓛_0|S| = -|S|, so E_S∫|S_t|dt = |S|. Let

&emsp;c_* = E_({o})∫f(S_t)dt and ξ(S) = E_S∫(f(S_t) - c_*|S_t|)dt.

Then ξ is bounded, ξ(∅) = ξ({y}) = 0, and 𝓛_0ξ = -f + c_*|S|. In the full model a state of the island joins A at a rate that is larger by x and leaves at a rate that is smaller by x. An empty island gives no contribution since ξ({y}) = 0. So the sum Ξ of ξ over all islands satisfies 𝓛Ξ = -Φ + c_*j + O(xj). By Lemma 2 E∫φΦdt = c_*E∫φj dt + O(1). By Lemma 1 cut = Rj(1-x) + 𝓛q, so again by Lemma 2 and (2)

&emsp;R·E∫φj dt = E∫φ·cut dt + O(1) = Σ_(2≤j≤n/2) 1/j + O(1) = ln n + O(1).

Together

&emsp;K - EC = (c_*/R²)·ln n + O(1). (4)

**Lemma 3.** c_* = I/2.

Proof. Write ⟨X⟩ for E_({o})∫X(S_t)dt under 𝓛_0, N = |S|, and M = Σ_(y,z∈S) r(y,z). By duality with coalescing killed walks, and since the last common walk lives for a time of mean 1,

&emsp;⟨Σ_(y,z,w∈S) F(y,z,w)⟩ = Σ_(z,w) F(o,z,w)r_3(o,z,w)

for functions F that are invariant under the transitive group, and similarly for pairs with r. So ⟨N⟩ = 1, ⟨N²⟩ = R, ⟨M⟩ = ϱ, 2⟨q⟩ = ϱ - 1, ⟨Nq⟩ = (⟨NM⟩ - R)/2, and ⟨N(N²-M)⟩ is the sum in the definition of I.

Moreover ⟨𝓛_0X⟩ = -X({o}) if X(∅) = 0. Let e be the total rate p between S and its complement. We have 𝓛_0q = e - (R-1)N and 𝓛_0N³ = -3N³ + 6Ne + 3N² - N. This gives ⟨e⟩ = R - 1 and ⟨Ne⟩ = (⟨N³⟩ - R)/2. The product rule gives

&emsp;𝓛_0(Nq) = N𝓛_0q + q𝓛_0N + Σ rate·|q'-q| = Ne - (R-1)N² - Nq + 4q + 4Q + 𝓛_0q,

because the steps down contribute 2q + 2Q and the steps up 𝓛_0q more. As q({o}) = 0, both ⟨𝓛_0(Nq)⟩ and ⟨𝓛_0q⟩ are 0. So

&emsp;4⟨Q⟩ = ⟨Nq⟩ - ⟨Ne⟩ + (R-1)R - 4⟨q⟩ = (⟨NM⟩ - ⟨N³⟩)/2 + R² - R - 4⟨q⟩,

and c_* = 4⟨Q⟩ - 2(R-2)⟨q⟩ = (⟨NM⟩ - ⟨N³⟩)/2 + R² - R - R(ϱ-1) = I/2. ∎

By (4) and Lemma 3, Theorem 1 follows from I > 0, that is, from Theorem 3.

*Corollary 2.* Dividing all rates by n does not change the sign of K - EC. The network then has the rate 1/n between all states and the additional rate p = g/n in [δ,δ'] inside the blocks. All constants above are bounded for these p. For ξ this holds since |f(S)| ≤ c|S| with c = c(m,δ') and E_S∫|S_t|dt = |S| give |ξ(S)| ≤ 2c|S|. The numbers r and r_3 solve linear systems that are nonsingular and depend continuously on p. So I/(2R²) is continuous and positive on [δ,δ'], and one b_0 is enough. ∎

## 4. Proof of Theorem 3

On functions on U³ let ⟨f,g⟩ = (1/m)Σfg and H = 3 - L_1 - L_2 - L_3. This operator is symmetric and positive. Let P_t = e^(tL) and q_t = e^(-t)P_t, so H⁻¹ is the integral over t of q_t ⊗ q_t ⊗ q_t. Let Δ be the set of the triples in which two arguments agree, and let r_12, r_13, r_23 be r of two of the arguments. (Here q_t is not the function q of Section 3.)

**An energy identity.** Outside Δ, Hr_3 = 0. On Δ, r_3 = h with h = (r_12 + r_13 + r_23 - 1)/2: if y = z this is r(y,w). So 𝓔 := ⟨r_3,Hr_3⟩ = ⟨h,Hr_3⟩ = ⟨Hh,r_3⟩. By (1) Hr_12 = r_12 + 2R·1{y = z}, and ⟨1{y = z},r_3⟩ = Σ_w r(o,w) = R. So 𝓔 = 3R² - (3/2)⟨r_3,1-r_12⟩, which means

&emsp;Σ_(z,w) (1-r(o,z))r_3(o,z,w) = 2R² - (2/3)𝓔 and I = (2/3)(𝓔 - 3Rϱ).

So we have to show 𝓔 > 3Rϱ.

**A lower bound for the energy.** Let ν = R(r_13·1{y=z} + r_12·1{z=w} + r_12·1{y=w}). Since ⟨Hr_3-ν, H⁻¹(Hr_3-ν)⟩ ≥ 0,

&emsp;𝓔 ≥ 2⟨ν,r_3⟩ - ⟨ν,H⁻¹ν⟩ = 6Rϱ - ⟨ν,H⁻¹ν⟩.

Hence ⟨ν,H⁻¹ν⟩ < 3Rϱ is enough. The left side is R²(3𝓢 + 6𝓣), where 𝓢 comes from one of the three terms of ν with itself and 𝓣 from two different terms. Let r_t = q_tr = R∫_t^∞ q_s ds. All these matrices are functions of L, and r_t has the derivative -Rq_t.

- 𝓣 = ∫Σ_(y,u) q_t(o,y)q_t(o,u)r_t(o,u)r(y,u)dt = ∫Σ_u q_t(o,u)r_t(o,u)²dt = (1/(3R))Σ_u r(o,u)³.
- 𝓢 = ∫Σ_y q_t(o,y)²(r_tr)(o,y)dt. The matrix r_tr is positive semidefinite and invariant, so its entries are at most its diagonal value. Hence 𝓢 ≤ ∫q_(2t)(o,o)(r_tr)(o,o)dt. Let κ(t) = r_t(o,o), so κ(0) = 1. Then Rq_(2t)(o,o) = -½(d/dt)κ(2t), and (r_tr)(o,o) has the value ϱ at t = 0 and the derivative -Rκ(t). Integration by parts gives R𝓢 ≤ (ϱ - X)/2 with X = R∫_0^∞ κ(2t)κ(t)dt.

So R(𝓢+2𝓣) ≤ (ϱ-X)/2 + (2/3)Σ_u r(o,u)³. This is less than ϱ, as required, if

&emsp;Σ_u r(o,u)³ < ¾(ϱ + X). (5)

**Proof of (5).** From here on k is the function k(t) = q_t(o,o) = (1/m)Σ_i e^(-(1+l_i)t), where the l_i are the eigenvalues of -L. It is log-convex. So for fixed s the function g_s(η) = k(ηs)k((1-η)s) does not increase for 0 ≤ η ≤ ½. It is not constant, because p ≠ 0 gives at least two different l_i.

*Left side.* We have r³ = R³∫∫∫q_(a_1)q_(a_2)q_(a_3) da_1 da_2 da_3 entrywise. If a_3 is the largest of the three numbers, then Σ_u q_(a_1)q_(a_2)q_(a_3)(o,u) ≤ k(a_3)Σ_u q_(a_1)(o,u)q_(a_2)(o,u) = k(a_3)k(a_1+a_2). Let s = a_1+a_2+a_3, and let η ≤ ½ be the smaller one of a_3/s and 1 - a_3/s. Then

&emsp;Σ_u r(o,u)³ ≤ R³∫_0^∞ s²∫_0^½ g_s(η)W(η)dη ds, W(η) = 3η + 3·max(3η-1,0).

The first term belongs to a_3 = (1-η)s, where a_1 may take values in an interval of length ηs, the second to a_3 = ηs, where a_1 and a_2 are at most a_3, which leaves the length (3η-1)s. The factor 3 counts the choices of the largest number.

*Right side.* As R∫k = 1, we have ϱ = R²∫uk(u)du = R³∫∫uk(u)k(v)du dv, and X = R³∫∫min(u/2,v)k(u)k(v)du dv. With s = u+v and the smaller one η of u/s and v/s

&emsp;¾(ϱ+X) = R³∫_0^∞ s²∫_0^½ g_s(η)Y(η)dη ds, Y(η) = ¾[1 + η/2 + min((1-η)/2,η)].

*Comparison.* Let Z(η) = ∫_0^η (Y-W). For η ≤ ⅓ it is ¾η - (15/16)η². For ⅓ ≤ η ≤ ½ it is -6η² + (33/8)η - 9/16, which is concave, 7/48 at ⅓ and 0 at ½. So Z > 0 on (0,½) and Z(½) = 0. As g_s does not increase and is not constant, ∫g_s(Y-W)dη = -∫Z dg_s > 0. This proves (5) and Theorem 3. ∎

## 5. Scope

The proofs are not formalized. The number b_0 is not explicit. For fixed n ≥ 5, small rates p are covered by part 4 of Theorem V in [`TRANSITIVE.md`](TRANSITIVE.md). For large p compare Theorem C in [`CLUSTER.md`](CLUSTER.md), which needs a connected p. `sim/transitive/islands.py` compares Theorem 1 with numerical values of K - EC for complete islands with 2 and 3 states and tests Theorem 3 on cyclic networks.
