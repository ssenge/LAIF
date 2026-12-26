# Finite depth and neural collapse: the optimal code for three and four classes

Written 26 Dec 2026.

In a deep linear network trained as a classifier with K balanced classes, neural collapse sends the classes to the corners of a regular simplex. Depth favours low rank instead: in the limit of infinite depth, the optimal logit matrix among positive semidefinite matrices with equal class norms is the regular K-gon, of rank 2 [1, Theorem 3.2]. What is optimal at a given finite depth was left open in [1, Section 3.3]. This page answers the question for K = 3 and K = 4 over all logit matrices, and gives upper and lower bounds and explicit codes for larger K.

**Setting.** The deep unconstrained features model of [1] has L + 1 matrix factors, Z = W_L ⋯ W_1 H, all with inner width at least K. The max-margin problem is to make the total squared norm of the factors as small as possible, subject to margin 1. With p = 2/(L + 1) it reduces to [1, eq. (25)]

    V(K, p) = min Σᵢ σᵢ(Z)^p   over Z ∈ ℝ^{K×K} with Z_cc − Z_c′c ≥ 1 for all c′ ≠ c,

with the sum over the nonzero singular values σᵢ. For completeness, the reduction is proved in Section 0. Three codes occur below.

- **Simplex** (neural collapse): Z = J := I − 11ᵀ/K, with value K − 1.
- **Pair code**: the classes are split into antipodal pairs, Z = Σ (e_i − e_j)(e_i − e_j)ᵀ over the pairs, plus the column e_s − 1/K for the single class s when K is odd. Its value is ⌊K/2⌋ 2^p, plus ((K − 1)/K)^{p/2} for odd K. For K = 4 this is a square in the plane. For even K it is the low-rank structure of [2, eq. (5)]. For odd K it is the centred form of a code used in [1, eq. (16)], where the last term is 1.
- **Polygon**: the regular K-gon, with value 2r^p, r = K/(4 sin²(π/K)).

## Results

**Theorem 1 (four classes, every depth).** For every real p in (0, 1],

    V(4, p) = min{3, 2^{1+p}}.

So for K = 4 the simplex is the only minimizer at L = 1 and L = 2, and for every L ≥ 3 the square is the only minimizer up to relabelling the classes, with value 2^{1+2/(L+1)}. This holds over all feasible Z, with no symmetry or norm condition. The two values are equal at p* = log₂3 − 1 ≈ 0.585.

**Theorem 2 (three classes).** V(3, p) = 2 for every p in (0, 1], and the simplex attains it at every depth.

**Theorem 3 (five classes, L = 3).** The pair code for K = 5 has singular values 2, 2, √(4/5) and value 2√2 + (4/5)^{1/4} < 3.7742 at p = 1/2. This is below the regular pentagon (3.8042...) and the simplex (4). So at K = 5, L = 3 neither the simplex nor the polygon is optimal.

**Theorem 4 (which of the three codes is best).** Among these three codes, the smallest value is attained as follows.

| K | simplex | pair code | polygon |
|---|---|---|---|
| 4 | L ≤ 2 | L ≥ 3 | equal to the pair code |
| 5 | L ≤ 2 | L = 3 | L ≥ 4 |
| 6 | L = 1 | L = 2, 3, 4 | L ≥ 5 |
| 7 | L = 1 | L = 2, 3 | L ≥ 4 |
| ≥ 8 | L = 1 | L = 2, 3, 4 | L ≥ 5 |

**Theorem 5 (many classes).** With d = ⌈16 ln K⌉ and K ≥ 2,

    (K − 1)^p ≤ V(K, p) ≤ d^{1−p} (2K)^p.

So at fixed L ≥ 2 the optimal value grows like K^{2/(L+1)}, up to a factor of order (log K)^{1−p}, while the simplex and the pair code grow like K. For K ≥ 1000 and every L ≥ 2, neither the simplex nor the pair code is optimal: a code of rank at most ⌈16 ln K⌉ is better.

**Scope.** The statements are about the global minimizers of the max-margin problem above. Which of them gradient descent reaches is a separate question. Theorem 3 gives an upper bound and does not claim that the pair code is optimal for K = 5, and Theorem 4 compares the three codes only. That the simplex is not optimal for L = 2, K ≥ 6 and for L ≥ 3, K ≥ 4 is already in [1, Theorem 3.1], and in [2, Theorem 1] for the cross-entropy loss with weight decay. Earlier work showed the same effect for the squared loss with ReLU layers [3].

## Proofs

Write F_p(Z) = Σ σᵢ^p with p = 2/(L + 1).

### 0. Preliminaries

**The reduction.** Let Z = A_1 ⋯ A_{L+1}. Hölder's inequality for Schatten norms with 1/p = (L + 1)/2 gives F_p(Z)^{1/p} ≤ Π ‖A_l‖_F, so by the inequality between arithmetic and geometric means Σ ‖A_l‖_F² ≥ (L + 1) Π ‖A_l‖_F^{2/(L+1)} ≥ (L + 1) F_p(Z). For Z = UΣVᵀ, equality holds when the factors are UΣ^{1/(L+1)}, Σ^{1/(L+1)}, ..., Σ^{1/(L+1)}Vᵀ. With n samples per class, Z = [Z_1, ..., Z_n] with each Z_i feasible (after a permutation of columns), ZZᵀ = Σ Z_iZ_iᵀ, and since A ↦ tr A^{p/2} is concave on positive semidefinite matrices, F_p(Z) ≥ n^{p/2} · (1/n) Σ F_p(Z_i) ≥ n^{p/2} V(K, p), with equality for equal blocks that are optimal.

**(0.1) Centring.** JZ is feasible, because each column is shifted by a constant, and (JZ)ᵀ(JZ) = ZᵀZ − K vvᵀ with Kv = Zᵀ1. So F_p(JZ) ≤ F_p(Z), strictly if v ≠ 0. From now on 1ᵀZ = 0. The centred feasible set is closed and F_p is continuous and coercive on it, so the minimum is attained.

**(0.2) Form.** Then Z = J(I − M) with M ≥ 0 entrywise and zero diagonal: put M_{c′c} = Z_cc − Z_{c′c} − 1.

**(0.3) Trace.** Σ σᵢ ≥ tr Z = K − 1 + (ΣM)/K ≥ K − 1.

**(0.4) Convex combinations.** Let z_c be column c of Z. If x is a convex combination of the e_c′ with c′ ≠ c, then z_c · (e_c − x) ≥ 1.

### 1. Four classes

Let σ_1 ≥ σ_2 ≥ σ_3 ≥ 0 be the singular values of the centred Z (the fourth is 0), and b = σ_3.

**Lemma 1.** If b < 1/2, then √(σ_1σ_2) ≥ 2 − √2 b.

*Proof.* Write Z = Σ σᵢuᵢvᵢᵀ with u_1, u_2, u_3 an orthonormal basis of the complement of 1. Put t = u_3, a_c = (u_1c, u_2c), b_c = (σ_1v_1c, σ_2v_2c), β_c = b v_3c. Then Σ a_ca_cᵀ = I, the matrix B with columns b_c has √det(BBᵀ) = σ_1σ_2, Σ β_c² = b² (all β_c = 0 if b = 0), and z_c · y = b_c · (Uy) + β_c (t · y) with U = [u_1 u_2]ᵀ, Ue_c = a_c. Also Σ t_c = 0, Σ t_ca_c = 0, Σ t_c² = 1.

*(i) One sign against the rest does not occur.* Suppose, after a change of sign and a relabelling, t_4 = −s < 0 and t_1, t_2, t_3 ≥ 0 with sum s. Take x = Σ_{i≤3} (t_i/s) e_i. Then U(e_4 − x) = 0 and t · (e_4 − x) = −s − (1 − s²)/s = −1/s. By (0.4), −β_4/s ≥ 1, so b ≥ s. Since s² ≥ t_1² + t_2² + t_3² = 1 − s², b ≥ 1/√2, a contradiction. A nonzero t with sum zero and a zero entry has exactly one positive or exactly one negative entry, so it is covered too.

*(ii) Two against two.* Relabel so that t = (t_1, −t_2, t_3, −t_4) with all t_i > 0, and τ = t_1 + t_3 = t_2 + t_4. The segments a_1a_3 and a_2a_4 meet at O = (t_1a_1 + t_3a_3)/τ = (t_2a_2 + t_4a_4)/τ. From 1 = Σ t_i² ≥ τ²/2 + τ²/2 we get τ ≤ 1. The 4×4 matrix with rows ½1, u_1, u_2, t is orthogonal, so its cofactors along t have modulus t_c. Hence twice the area of the triangle without a_c is 2t_c, and the diagonals D_1 = a_3 − a_1, D_2 = a_4 − a_2 satisfy |D_1 × D_2| = 2τ.

Let G ∈ SL(2), b′_c = Gb_c, a′_c = G^{−T}a_c. The products b_c · a_c, ratios on lines and |D_1 × D_2| do not change. Put ρ_c = |a′_c − O′|, so ρ_1 = t_3|D′_1|/τ, ρ_3 = t_1|D′_1|/τ, ρ_2 = t_4|D′_2|/τ, ρ_4 = t_2|D′_2|/τ. Let φ be the angle between a′_1 − O′ and a′_2 − O′, with 0 < φ ≤ π/2 after exchanging the names 2 and 4 if needed. The angle between a′_3 − O′ and a′_4 − O′ is also φ.

There are x_1 in [O′, a′_2] and x_2 in [O′, a′_1] with |a′_1 − x_1| |a′_2 − x_2| ≤ ρ_1ρ_2 sin φ. Indeed, if ρ_1 cos φ ≤ ρ_2, let x_1 be the foot of the perpendicular from a′_1, at distance ρ_1 sin φ, and x_2 = O′. Otherwise ρ_2 cos φ < ρ_1, and the roles are exchanged. The same holds for the pair (3, 4). Moreover ρ_1ρ_2 sin φ = t_3t_4|D′_1 × D′_2|/τ² = 2t_3t_4/τ and ρ_3ρ_4 sin φ = 2t_1t_2/τ.

Lift x_1 to the same convex combination x of e_2 and e_4. Then t · (e_1 − x) = δ_1 with 0 < δ_1 ≤ t_1 + max(t_2, t_4) ≤ √2, because t_i² + t_j² ≤ 1. The same holds for c = 2, 3, 4 up to sign. By (0.4),

    |b′_c| |a′_c − x_c| ≥ 1 − |β_c| δ_c ≥ w_c := 1 − s_c,   s_c := √2 |β_c| ≤ √2 b < 1.

The numbers w_c > 0 do not depend on G. With |b′_1|² + |b′_2|² ≥ 2|b′_1||b′_2| and the same for (3, 4),

    ½ Σ_c |Gb_c|² ≥ (τ/2) [ w_1w_2/(t_3t_4) + w_3w_4/(t_1t_2) ].

Put X² = w_1w_2, Y² = w_3w_4, x = √(t_1t_2), y = √(t_3t_4). By Cauchy-Schwarz x + y ≤ √((t_1 + t_3)(t_2 + t_4)) = τ. Hölder's inequality gives (X^{2/3} + Y^{2/3})³ ≤ (X²/y² + Y²/x²)(x + y)². With (r + s)³ ≥ 8(rs)^{3/2}, the right side of the display is at least (X^{2/3} + Y^{2/3})³/(2τ) ≥ 4XY/τ ≥ 4XY. The infimum over G ∈ SL(2) of ½ tr(GBBᵀGᵀ) is √det(BBᵀ) = σ_1σ_2, so σ_1σ_2 ≥ 4√(w_1w_2w_3w_4).

*The product.* Σ s_c² = 2b² < 1/2. For s, s′ ≥ 0 with s² + s′² = S ≤ 1/2, the sum m = s + s′ lies in [√S, √(2S)] with 2S ≤ 1, and (1 − s)(1 − s′) = 1 − m + (m² − S)/2 is nonincreasing in m there, so it is at least (1 − √(S/2))². Apply this to (s_1, s_2) and (s_3, s_4), with sums S and S′, and then to √(S/2) and √(S′/2), whose squares sum to b². This gives Π w_c ≥ (1 − b/√2)⁴ and σ_1σ_2 ≥ 4(1 − b/√2)². ∎

**Lemma 2.** If σ_1 ≤ 3, then e_2 := σ_1σ_2 + σ_1σ_3 + σ_2σ_3 ≥ 3.

*Proof.* The second compound matrix of Z has singular values σᵢσⱼ and trace E_2(Z), the sum of the principal 2×2 minors, so e_2 ≥ E_2(Z). For Z = J(I − M) with column sums m_c and row sums r_c of M, expansion gives E_2(Z) = 3 + ½ΣM_ij − ½ tr M² + ¼Σ_c m_cr_c. For i < j put x = M_ij, y = M_ji. Then tr M² = 2Σ_{i<j} xy, and both m_ir_i and m_jr_j contain xy, so Σ m_cr_c ≥ 2Σ_{i<j} xy. Hence E_2(Z) ≥ 3 + ½Σ_{i<j}(x + y − xy). Finally (e_i − e_j)ᵀZ(e_i − e_j) = 2 + x + y ≤ 2σ_1 ≤ 6, so x + y ≤ 4 and xy ≤ (x + y)²/4 ≤ x + y. ∎

**Proof of Theorem 1.** J has singular values 1, 1, 1. For a perfect matching P of the four classes, J(I − P) = I − P is feasible with singular values 2, 2. This is the square. The numerical inequalities marked (A1) to (A5) are proved by interval arithmetic in [`sim/check.py`](sim/check.py).

*Step 1: p = p\*, F ≥ 3.*

(a) b ≤ 0.48. By Lemma 1, F ≥ 2(2 − √2 b)^p + b^p =: f(b), which is concave on [0, 0.48], with f(0) = 2^{1+p*} = 3 and f(0.48) > 3.0048 (A1). So F ≥ 3, with equality only for b = 0.

(b) b ≥ 0.48. Suppose F ≤ 3. Then σ_1^p ≤ 3 − 2(0.48)^p, so σ_1 < 2.89 (A3) and e_2 ≥ 3 by Lemma 2. If b ≥ 1, then F ≥ 3 with equality only at (1, 1, 1). Let b < 1. Lower σ_1, and then σ_1 and σ_2 together, until (σ_1 + b)(σ_2 + b) = 3 + b² =: c². This keeps σᵢ ≥ b, because at σ_1 = σ_2 = b we have e_2 = 3b² < 3. On this curve σ_1 + b = ce^s and σ_2 + b = ce^{−s}, and h(s) = (ce^s − b)^p has h″ = p c e^s (ce^s − b)^{p−2}(p c e^s − b) > 0, since p(σ + b) ≥ 2pb > b. So h(s) + h(−s) is smallest at s = 0, and F ≥ ψ(a) = 2a^p + ((3 − a²)/(2a))^p, where a² + 2ab = 3 and 1 < a ≤ a_0 = √(3 + 0.48²) − 0.48 < 1.3174. Here ψ(1) = 3, ψ′(1) = 0, ψ″ > 0 on [1, 1.11], and ψ > 3 on [1.11, a_0] (A4). So F > 3 for b < 1.

*Step 2: p > p\*.* By monotonicity of power means, (F_p/3)^{1/p} ≥ (F_{p*}/3)^{1/p*} ≥ 1, so F_p ≥ 3, and equality forces σ_1 = σ_2 = σ_3 = 1.

*Step 3: p < p\*, F > 2^{1+p} unless σ = (2, 2, 0).* It is enough that Σ(σᵢ/2)^p ≥ 2. For y in [0, 1], y^p ≥ y^{p*}, strictly for 0 < y < 1.

(a) b ≤ 0.48. With g = min(√(σ_1σ_2), 2) ≥ 2 − √2 b, the sum is at least 2(g/2)^p + (b/2)^p ≥ 2(g/2)^{p*} + (b/2)^{p*} ≥ 2 by Step 1(a), strictly if b > 0. For b = 0, equality needs σ_1 = σ_2 = 2.

(b) b ≥ 0.48 and σ_1 ≤ 2. The sum is at least 2^{−p*}F_{p*} ≥ 3/2^{p*} = 2, strictly because 0 < b/2 < 1, unless b = 2, where the sum is 3.

(c) b ≥ 0.48, σ_1 > 2, 1/2 ≤ p < p*. Suppose F_p ≤ 2^{1+p} < 3. Then σ_1^p ≤ 3 − 2(0.48)^{p*} < 1.6982, so σ_1 < 1.6982² < 2.9 (A3) and e_2 ≥ 3 by Lemma 2. The sum S = σ_2 + σ_3 satisfies σ_1S + S²/4 ≥ 3, so S ≥ S_0 = 2(√(σ_1² + 3) − σ_1). By concavity and monotonicity F_p ≥ σ_1^p + 0.48^p + max(S_0 − 0.48, 0.48)^p > 2^{1+p} on [2, 2.9] × [1/2, p*] (A5), a contradiction.

(d) b ≥ 0.48, σ_1 > 2, p < 1/2. If b < 1/2, Lemma 1 applies. The function 2(2 − √2 b)^{1/2} + b^{1/2} is concave on [0, 1/2], equals 2√2 at 0 and exceeds it at 1/2 (A2), so the argument of (a), started from exponent 1/2, gives F > 2^{1+p}. If 1/2 ≤ b < 1, then σ_1 + σ_2 ≥ 3 − b by (0.3) with both at least b, so by concavity F ≥ (3 − 2b)^p + 2b^p. This is concave in b on [1/2, 1], with end values 2^p + 2^{1−p} > 2^{1+p} (as p < 1/2) and 3 > 2^{1+p}. If b ≥ 1, F ≥ 3.

*Uniqueness.* If σ = (1, 1, 1), then 3 = Σσᵢ ≥ tr Z = 3 + (ΣM)/4, so M = 0 and Z = J. If σ = (2, 2, 0), equality holds throughout Lemma 1 with b = 0 and w_c = 1. So τ = 1, X = Y = 1, and the equality cases give all t_i = 1/2: the points a_1, a_2, a_3, a_4 form a parallelogram centred at O = 0. BBᵀ = 4I, so take G = I. Then 4 = ½Σ|b_c|² forces |b_1| = |b_2|, |b_3| = |b_4| and |b_c||a_c − x_c| = 1, and |a_1 − x_1||a_2 − x_2| = 1/2, so |a_c − x_c|² = 1/2. From Σ a_ca_cᵀ = I we get 2(a_1a_1ᵀ + a_2a_2ᵀ) = I, so a_1 is orthogonal to a_2 and |a_c|² = 1/2. This is a square, with x_c = O and b_c = 2a_c. Hence Z = 2AᵀA = I − P. Minimizers that are not centred are excluded by (0.1). ∎

### 2. Three classes

The centred Z has rank at most 2 and F_p ≥ 2(σ_1σ_2)^{p/2}, so it is enough that σ_1σ_2 ≥ 1. As in Lemma 1, let a_c ∈ ℝ² with Σa_ca_cᵀ = I. For G ∈ SL(2), (0.4) gives ½Σ|b′_c|² ≥ ½Σ1/h_c², where h_c > 0 is the distance from a′_c to the opposite side, a segment. Twice the area of the triangle is D = √3. We need Σ1/h_c² ≥ 2. Let l_1 ≤ l_2 ≤ l_3 be the sides and γ the angle opposite l_3.

- If γ ≤ π/2, then h_c = D/l_c, and Weitzenböck's inequality Σl² ≥ 2√3 D gives Σ1/h² ≥ 2√3/D = 2.
- If γ > π/2, the distance at γ is D/l_3, the other two are l_1 and l_2, and D = l_1l_2 sin γ. Then D²Σ1/h² = l_3² + (l_1² + l_2²) sin²γ ≥ 2l_1l_2(1 + |cos γ| + sin²γ) ≥ 2√3 l_1l_2 sin γ, because s² − √3 s + 1 > 0. So again Σ1/h² ≥ 2√3/D = 2. ∎

### 3. Five classes, L = 3

    Z = [  1   0  −1/5   0  −1 ]
        [  0   1  −1/5  −1   0 ]
        [  0   0   4/5   0   0 ]
        [  0  −1  −1/5   1   0 ]
        [ −1   0  −1/5   0   1 ]

is feasible by inspection. The characteristic polynomial of ZᵀZ is x²(x − 4)²(x − 4/5), so the singular values are 2, 2, √(4/5). The pentagon has value 2√((5 + √5)/2) = 3.8042... ∎

### 4. The three codes

For odd K, the column of the single class is orthogonal to all e_i − e_j and has squared norm (K − 1)/K, which gives the value of the pair code with m = ⌊K/2⌋. The cases K = 4, ..., 40 with L ≤ 8 are checked by interval arithmetic.

*Monotonicity in L.* The ratio pair/polygon = ½[m(2/r)^p + ((1 − 1/K)^{1/2}/r)^p] has bases below 1 for K ≥ 5, where the last term is present for odd K only. So it increases as p falls, and once the polygon is better it stays better for all larger L.

*Simplex.* At p = 1, the value K − 1 is at most each of the others by (0.3), and strictly smaller, because the pair code has value K for even K and more than K − 1 for odd K, and the polygon has 2r = K/(2 sin²(π/K)) ≥ K for K ≥ 4. For L ≥ 2 we have p ≤ 2/3. For odd K = 2m + 1 ≥ 7, pair ≤ m2^{2/3} + 1 < 2m = K − 1. For K = 5 the same holds from L = 3 on, and L = 2 is a finite case. For even K ≥ 6, pair = m2^p < 2m − 1, since 2^{2/3} < 5/3.

*Pair code against polygon, K ≥ 8.*

- K even, p = 2/5: (pair/polygon)⁵ = K³ sin⁴(π/K)/16 ≤ π⁴/(16K) < 1. Smaller L follows by monotonicity.
- K even, p = 1/3: (pair/polygon)³ = K² sin²(π/K)/8 > 1, as K sin(π/K) increases in K and equals 3 at K = 6.
- K odd, K ≥ 9, p = 2/5: r ≥ K³/(4π²), so polygon ≥ 0.4597 K^{1.2}, while pair < 0.6598(K − 1) + 1. At K = 9 this is 6.279 < 6.420, and the first bound has the larger derivative.
- K odd, K ≥ 9, p = 1/3: K sin(π/K) ≥ 9 sin 20° > 3.078, so polygon ≤ 0.5955K, while pair > 0.6299(K − 1) + 0.98 > 0.6299K + 0.35. ∎

### 5. Many classes

*Lower bound.* Σσᵢ^p ≥ (Σσᵢ)^p ≥ (K − 1)^p for p ≤ 1, by (0.3).

*Upper bound.* Let x_1, ..., x_K be independent and uniform in {±1/√d}^d. Hoeffding's inequality gives P(⟨x_i, x_j⟩ > 1/2) ≤ exp(−d/8) ≤ K^{−2}. There are K(K − 1)/2 pairs, so vectors with all ⟨x_i, x_j⟩ ≤ 1/2 exist. Then Z = 2XᵀX is feasible, since 2 − 2⟨x_i, x_j⟩ ≥ 1, and it has trace 2K and rank at most d. By concavity F_p ≤ d^{1−p}(2K)^p.

*Consequence.* d^{1−p}(2K)^p < (K/2)2^p exactly when d < K 2^{−1/(1−p)}. For p ≤ 2/3 it is enough that K > 8d, which holds for K ≥ 1000. The pair code has value at least (K/2)2^p, also for odd K, as (1 − 1/K)^{p/2} > 2^p/2 there. The simplex value K − 1 is larger still for K ≥ 6. ∎

## Reproduce

`python sim/check.py` (one core, about 15 seconds; needs numpy, sympy and mpmath) proves the inequalities (A1) to (A5) and the finite cases of Theorem 4 with interval arithmetic, checks the identities in Lemma 2 and Theorem 3 exactly, and tests Lemma 1 and Theorems 1 and 2 on 200,000 random matrices.

## References

1. C. Garrod, J. P. Keating, C. Thrampoulidis. The Implicit Bias of Depth: From Neural Collapse to Softmax Codes. ICML 2026, PMLR 306, arXiv:2605.23087.
2. C. Garrod, J. P. Keating. The Persistence of Neural Collapse Despite Low-Rank Bias. arXiv:2410.23169.
3. P. Súkeník, C. H. Lampert, M. Mondelli. Neural Collapse versus Low-rank Bias: Is Deep Neural Collapse Really Optimal? NeurIPS 2024, arXiv:2405.14468.
