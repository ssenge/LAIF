# Proofs: free order with three variables

## 1. Setting and results

Three independent nonnegative random variables X_1, X_2, X_3 satisfy 0 < E max(X_1,X_2,X_3) < ∞. Atoms are allowed and nothing else is assumed. A player fixes an order of the three labels before any value is seen, then sees the values one by one, may accept at most one, and decides at once. The ratio is E[accepted value]/E[max].

- **Known laws.** The player knows the laws. C_n is the infimum, over all laws of n variables, of the ratio of the best order with optimal stopping. Choosing the next label after seeing values gives nothing more: after a rejection the state is only the set of remaining labels, so the best continuation does not depend on the rejected values.
- **k samples.** The laws are unknown and the player has k independent samples of each label. The order may depend on the samples and on private randomness; the expectation includes both.
- **Order-only rules.** All decisions depend only on the labels and on the relative order of the values seen. Ties are broken by independent uniform marks on all samples and online values. R_n(k) is the best worst-case ratio of these rules.

**Theorem 1.** C_3 = 4/5. That is, for every triple of laws as above some fixed order with optimal stopping has expected reward at least (4/5) E max(X_1,X_2,X_3), and 4/5 cannot be replaced by a larger constant.

**Theorem 2.** 92/125 ≤ R_3(1) ≤ 0.7393 and 387/500 ≤ R_3(2) ≤ 0.7939.

Section 7 treats more than three variables: an exact finite reduction for C_n (Theorem 3), a merging inequality (Theorem 4) and two classes of laws for which the ratio is at least 4/5 (Theorems 5 and 6).

The proof of the lower bound in Theorem 1 is by hand (Sections 3 to 5), except for one inequality in at most seven real parameters, Lemma 4, which is verified by a computer in exact rational arithmetic. The finite parts of Theorem 2 are exact rational computations (Section 6).

**What is known.** The factor 4/5 for any number of variables with two-point laws, and the example in Section 2, are from [702]. For two variables with arbitrary laws, C_2 = 4/5 is in [701] and [703]. For three variables with arbitrary laws, Theorem 5 of [701] gives a ratio of at least about 0.7458. Over all n the tight constant for the best order is about 0.7454403321, with a computer-assisted proof [767]; C_3 = 4/5 is a value for the fixed horizon n = 3 and lies strictly above it. For three variables in random order, [700] gives an order-only rule with one sample per label and ratio about 0.704, which is optimal in its two-sided model. Choosing a uniformly random order is allowed here, so this is also a lower bound for R_3(1) and R_3(2).

## 2. Upper bound: C_3 ≤ 4/5

This is the example of [702], rescaled, with a third variable equal to 0. Let 0 < p < 1/2. Let X_1 be 2 or 0 with probability 1/2 each. Let X_2 be 1/p with probability p and 1 otherwise. Let X_3 = 0. Then E X_1 = 1 and E X_2 = 2 − p. The position of X_3 does not matter: accepting it pays 0. Opening X_1 before X_2 gives at most E max(X_1, 2−p) = 2 − p/2, and opening X_2 before X_1 gives at most E max(X_2, 1) = 2 − p. The maximum has mean 1 + (1−p)·3/2. As p → 0 the ratio tends to 2/(5/2) = 4/5. ∎

**Remark (three active variables).** The value 4/5 is also approached with three variables that all matter. Let X_1 and X_2 be 1 with probabilities p and q and 0 otherwise, with p, q > 0 and (1−p)(1−q) = 1/2. Let X_3 be 1/(2δ) with probability δ and 1/2 otherwise. As δ → 0 all six orders have value tending to 1, and E max → 1/2 + 1/2 + (1/2)(1/2) = 5/4.

## 3. Lower bound: reduction to three monotone functions

Let μ_i = E X_i, F_i(t) = Pr(X_i ≤ t), H_i(t) = E(X_i − t)^+ and T_i(v) = E max(X_i, v) = v + H_i(v). The order "i, then j, then k" has optimal value T_i(T_j(μ_k)). Scale so that the largest of the six values is 1 (it is positive, since E max > 0). To show: E max ≤ 5/4.

Since μ_k ≤ T_j(μ_k) ≤ T_i(T_j(μ_k)) ≤ 1, all arguments that occur are in [0,1]. Put r_i = H_i(1). As 1 − ΠF_i ≤ Σ(1−F_i),

E max = ∫_0^∞ (1 − ΠF_i) ≤ 1 − ∫_0^1 ΠF_i + r_1 + r_2 + r_3.   (1)

Let G_i(s) = F_i(1−s) on [0,1]. It is nonincreasing with values in [0,1], and H_i(1−s) = r_i + s − ∫_0^s G_i. As μ_i = H_i(0) ≤ 1, r_i ≤ ∫_0^1 G_i. Let σ_i be the least number with ∫_0^{σ_i} G_i = r_i, and let m_i = ∫_{σ_i}^1 G_i. Then:

- 1 − μ_k = m_k.
- 1 − T_j(1 − m_k) = ∫_0^{m_k} G_j − r_j.
- T_i(1−s) ≤ 1 if and only if ∫_0^s G_i ≥ r_i, that is, s ≥ σ_i.

So the six order constraints say that ∫_0^{m_k} G_j − r_j ≥ σ_i for {i,j,k} = {1,2,3}. As σ_i ≥ 0, this includes m_k ≥ σ_j, and

m_k ≥ σ_j and ∫_{σ_j}^{m_k} G_j ≥ σ_i.   (2)

Now replace G_i by 1 on [0,σ_i) and r_i by σ_i. This keeps monotonicity, m_i and (2). It raises r_i by ∫_0^{σ_i}(1−G_i), and it raises ∫_0^1 G_1G_2G_3 by at most the same amount, so Σr_i − ∫_0^1 G_1G_2G_3 does not decrease. Do this for i = 1, 2, 3 in turn. By (1) it is enough to prove the following.

**Proposition 1.** Let G_i: [0,1] → [0,1] be nonincreasing with G_i = 1 on [0,σ_i), σ_1 ≥ σ_2 ≥ σ_3 ≥ 0, let m_i = ∫_{σ_i}^1 G_i, and let (2) hold for all {i,j,k} = {1,2,3}. Then K := σ_1 + σ_2 + σ_3 − ∫_0^1 G_1G_2G_3 ≤ 1/4.

The order σ_1 ≥ σ_2 ≥ σ_3 is only a choice of labels. By (2) and G_j ≤ 1, σ_i + σ_j ≤ m_k ≤ 1, so σ_3 ≤ 1/2.

**Rescaling.** Let L = 1−σ_3, s = σ_3 + Lt, s_i = (σ_i−σ_3)/L, ε = σ_3/L and M_i = m_i/L, and write G_i again for the functions of t in [0,1]. Then s_3 = 0, 1/L = 1+ε, G_i = 1 on [0,s_i) and M_i = ∫_{s_i}^1 G_i. With ∫ short for ∫_0^1 G_1G_2G_3 in the new variable, K = 2σ_3 + L(s_1 + s_2 − ∫), and the claim K ≤ 1/4 becomes

s_1 + s_2 − ∫ ≤ 1/4 − 7ε/4.   (3)

With z := s_1 + ε, (2) becomes

- (a) ∫_{s_2}^{M_3−ε} G_2 ≥ z,  (b) ∫_0^{M_2−ε} G_3 ≥ z,
- (c) ∫_{s_1}^{M_3−ε} G_1 ≥ s_2+ε,  (d) ∫_0^{M_1−ε} G_3 ≥ s_2+ε,
- (e) ∫_{s_1}^{M_2−ε} G_1 ≥ ε,  (f) ∫_{s_2}^{M_1−ε} G_2 ≥ ε,

with every upper limit at least the lower one.

## 4. The parameters and a lower bound for ∫ G_1G_2G_3

Put d = M_3 ≤ 1, ℓ = d−ε and λ = ℓ−s_2. By (a), λ ≥ z. By (c), s_1 ≤ ℓ. Chebyshev's inequality is used in this form: for nonincreasing nonnegative functions on an interval, the mean of a product is at least the product of the means.

**Case ε = 0.** If λ = 0 then z = 0, so s_1 = s_2 = 0 and (3) is clear. Otherwise let g be the mean of G_3 on [0,ℓ] = [0,d]; then g ≥ d. By Chebyshev, ∫ ≥ g ∫_0^ℓ G_1G_2 = g(s_2 + ∫_{s_2}^ℓ G_1G_2) ≥ g(s_2 + z²/λ), because (c) gives ∫_{s_2}^ℓ G_1 ≥ (s_1−s_2) + s_2 = z and (a) gives ∫_{s_2}^ℓ G_2 ≥ z. As z − gz²/λ ≤ λ/(4g) and λ = d − s_2 ≤ g − s_2,

s_1 + s_2 − ∫ ≤ λ/(4g) + s_2(1−g) ≤ 1/4 − s_2(2g−1)²/(4g) ≤ 1/4.

**Case ε > 0.** Now λ ≥ z ≥ ε > 0, so 0 < ℓ < 1. Let J = 1−ℓ = 1−d+ε and r = ε/J in (0,1], so 1−d = J(1−r). Let g and h be the means of G_3 on [0,ℓ] and on [ℓ,1]; then d ≤ g ≤ 1, 0 ≤ h ≤ d and gℓ + hJ = d. Write g = d + θ(1−d) with θ in [0,1]; then h = d − (1−r)θℓ. Further let

- A_i = ∫_{s_2}^ℓ G_i and T_i = ∫_ℓ^1 G_i for i = 1, 2. Then A_1 ≥ (s_1−s_2) + s_2 + ε = z by (c), A_2 ≥ z by (a), and A_i ≤ λ.
- x = M_2−ε, so A_2+T_2 = x+ε. By (b), x ≥ z. As M_2 ≤ 1−s_2, x ≤ 1−s_2−ε.
- y = M_1−ε−s_2, so A_1+T_1 = z+y. By (f), y ≥ ε.

For Φ(X) = ∫_0^X G_3 we have Φ(X) ≤ d − h(1−X) if X ≤ ℓ, and Φ(X) ≤ min(d, gX) if X ≥ ℓ. So (b) and (d) imply that these bounds are at least z at X = x, and at least s_2+ε at X = s_2+y.

**Lemma 2.** ∫ ≥ S(A_1,A_2), where

S(A_1,A_2) := g s_2 + (g/λ)[A_1A_2 + (λ−A_1)π] + h T_1T_2/J,

with T_1 = z+y−A_1, T_2 = x+ε−A_2, c = s_1−s_2 = z−ε−s_2, and π = max(0, ελ−yA_2)/(λ−y) if y ≤ c, π = 0 otherwise.

*Proof.* By Chebyshev the integral over [ℓ,1] is at least hT_1T_2/J, and the integral over [0,ℓ] is at least g∫_0^ℓ G_1G_2 = g(s_2+I) with I = ∫_{s_2}^ℓ G_1G_2 ≥ A_1A_2/λ. This is the claim if y > c. Let y ≤ c. Note c < z ≤ λ. Let P = ∫_{s_2}^{s_1} G_2 and let w = (A_1−c)/(λ−c) ≤ 1 be the mean of G_1 on [s_1,ℓ]. As G_1 = 1 on [s_2,s_1), I ≥ P + w(A_2−P). By (f), ∫_{s_2}^{s_2+y} G_2 ≥ ε. The mean of G_2 on [s_2+y,s_1] is at least its mean on [s_2+y,ℓ], so

P ≥ [ε(λ−c) + (c−y)A_2]/(λ−y), that is, P − cA_2/λ ≥ (λ−c)(ελ−yA_2)/(λ(λ−y)).

Also P ≥ cA_2/λ. So P ≥ cA_2/λ + (λ−c)π/λ. Since wA_2 + (1−w)cA_2/λ = A_1A_2/λ and 1−w = (λ−A_1)/(λ−c), we get I ≥ A_1A_2/λ + (λ−A_1)π/λ. ∎

**Lemma 3.** Let

- A_2* = max(z, (x+ε)λ/(1−s_2)) and A_2† = min(x+ε, max(A_2*, ελ/y)),
- u* = max(0, [y(ℓ−x)−s_2J]/(1−x), (z+y)λ/(1−s_2) − z) and ū = min(y, λ−z).

Then x < 1, u* ≤ ū and A_2* ≤ x+ε, and:

1. ∫ is at least the minimum of S(z+u, A) over u in {u*, ū} and over A in {A_2*} if y > c, A in {A_2*, A_2†} if y ≤ c.
2. If π is replaced by 0 in S, then ∫ ≥ S(z+u*, A_2*), and this last quantity is nondecreasing in y when all other parameters are fixed.

*Proof.* (i) *Constraints.* 1−x ≥ s_2+ε > 0. Means of G_i decrease and λ+J = 1−s_2, so A_i/λ ≥ T_i/J. For i = 2 this gives A_2 ≥ (x+ε)λ/(1−s_2), so A_2 ≥ A_2*; for i = 1 it gives A_1 ≥ (z+y)λ/(1−s_2). Let u = A_1−z, so T_1 = y−u. If x ≥ ℓ, the middle term of u* is at most 0. If x < ℓ, then by (e) ∫_{s_1}^x G_1 ≥ ε, and G_1 ≥ T_1/J on [x,ℓ), so z+u = A_1 ≥ c + ε + (y−u)(ℓ−x)/J. With c + ε = z − s_2 and J+ℓ−x = 1−x this is u ≥ [y(ℓ−x)−s_2J]/(1−x). Finally u ≤ λ−z since A_1 ≤ λ, and u ≤ y since T_1 ≥ 0. So u lies in [u*, ū]. Also T_2 ≥ 0 gives A_2 ≤ x+ε.

(ii) *In A_2.* Fix the true A_1. As a function of A_2, S is convex and piecewise linear, with a kink only at ελ/y (none if y > c). Where π = 0 its slope is gA_1/λ − hT_1/J ≥ 0, since g ≥ h and A_1/λ ≥ T_1/J. So the minimum over [A_2*, x+ε] is at A_2* if y > c, and at A_2* or at A_2† if y ≤ c.

(iii) *In A_1.* For fixed A_2, S is affine in A_1, so its minimum over [z+u*, z+ū] is at an end. This proves 1.

(iv) *Without π.* At the true A_2 the slope in A_1 is gA_2/λ − hT_2/J ≥ 0, so A_1 may be lowered to z+u*. There A_1/λ ≥ T_1/J still holds, by the last term of u*, so the slope in A_2 is nonnegative and A_2 may be lowered to A_2*. This proves the bound in 2. For the monotonicity, note that T_2 = x+ε−A_2* ≥ 0 does not depend on y, and that S(z+u*, A_2*) is nondecreasing in u* and in T_1 = y−u*. Both are nondecreasing in y: the last term of u* has slope λ/(1−s_2) in [0,1]. If x ≤ ℓ the middle term has slope (ℓ−x)/(1−x) in [0,1]. If x > ℓ the middle term is at most 0 for every y ≥ 0 and can be left out. So u* is a maximum of 0 and of functions with slope in [0,1]. ∎

## 5. The finite-dimensional inequality

Write y = Yε, u = Uε, x = z+ξ, and let G = (S − gs_2 − gz²/λ)/ε. Note Y ≥ 1. We use

z − gz²/λ = λ/(4g) − (2gz−λ)²/(4gλ) and λ = g − θ(1−d) − ε − s_2.

With (1−d)/ε = (1−r)/r they give z + s_2 − S − 1/4 + 3ε/4 = εM, where

M := −(2gz−λ)²/(4gλε) − (1−r)θ/(4gr) − s_2(2g−1)²/(4gε) + 3/4 − 1/(4g) − G.

Since s_1 = z − ε, (3) follows from ∫ ≥ S and

M ≤ 0.   (4)

Explicitly, at (A_1,A_2) with A_1 = z+Uε,

G = gzU/λ + h(Y−U)(ξ/J + r) + D(A_2−z)/ε + g(1−A_1/λ)π̂,  D = gA_1/λ − hr(Y−U),

where π̂ = π/ε = max(0, λ−YA_2)/(λ−y) if y ≤ c, and π̂ = 0 otherwise. So M is an explicit function of (r, J, θ, s_2, z, ξ, Y) and of the pair (u, A_2).

**Lemma 4 (verified in exact rational arithmetic).** Let 0 < r ≤ 1, 0 < J < 1, ε = rJ, θ in [0,1], s_2 ≥ 0 and ξ ≥ 0, and let the following constraints hold:

- c = z−ε−s_2 ≥ 0, λ ≥ z, h ≥ 0 and x ≤ 1−s_2−ε;
- the bound for Φ(x) in Section 4 is at least z;
- u* ≤ ū.

Then M ≤ −10^(−6) in both of these situations:

- *First part:* 1 ≤ Y ≤ 3, the bound for Φ(s_2+y) in Section 4 is at least s_2+ε, and (u, A_2) is any of the pairs in part 1 of Lemma 3.
- *Second part:* Y = 3, π = 0, and (u, A_2) = (u*, A_2*). Here the constraint on Φ(s_2+y) is not used.

**Conclusion.** If 1 ≤ Y ≤ 3, part 1 of Lemma 3 and the first part of Lemma 4 give (4). Let Y > 3. Drop π. By part 2 of Lemma 3, Y may be lowered to 3 with all other parameters fixed. The point with Y = 3 is still admissible for the second part of Lemma 4: among the constraints used there only u* ≤ ū involves y. At Y = 3 it still holds, since u* is nondecreasing in y and so stays at most λ−z, and since every positive term of u* is at most y (for the last one because λ ≤ 1−s_2). So (4) holds for every Y ≥ 1. This gives (3), Proposition 1 and C_3 ≥ 4/5. With Section 2 this proves Theorem 1. ∎

**How Lemma 4 is verified.** The constraints imply s_2 ≤ 1/2, z ≤ 1 and ξ ≤ 1, so the parameters lie in the box [0,1]³ × [0,1/2] × [0,1]² × [1,3].

The programs in `code/exact/` use only integers and exact fractions: no floating-point number and no rounding enters a decision. Two charts cover the domain, s_2 = rq with 0 ≤ q ≤ 3 and r = s_2p with 0 < p ≤ 1/3, for each of the two parts of the lemma. The root boxes are divided into 4352 cells (4096 and 64 for the first chart, 128 and 64 for the second). A cell is halved repeatedly until, on each box, a rational upper bound of M is at most −10^(−6) or the constraints exclude every point of the box. The bound and its proof are in the header of `code/exact/bound.py`. Boxes that touch ε = 0 are decided like all others, and nothing is cut off. The constraint u* ≤ ū is not used to exclude boxes; it is used in the proof of the bound in the form A_1 ≤ λ, which makes the term with π nonnegative. The bound covers the second value of A_2 in Lemma 3 with and without the cut at x+ε.

The final boxes form the certificate. A checking program tests in exact arithmetic that they tile every cell, evaluates the bound again on each of them, and confirms that all 4352 cells are present. The result is 328,646 boxes and M ≤ −10^(−6) on the whole admissible set. This proves Lemma 4. ∎

**Cross-check with interval arithmetic.** Two floating-point programs confirm the lemma in a different way; the proof does not depend on them. Each covers this box by smaller boxes. On each of them it computes an upper bound of M that holds on the whole box, with every operation rounded outward, or it shows that some constraint fails on the whole box. A box that is not decided is halved. The box contains points with ε = 0, r = 0 or J = 0. They do not belong to the domain, but boxes that touch them do contain points of the domain, and they are decided as well: divisions by ε, J and r are made only in terms of known sign. Nothing is cut off.

These two programs use the following facts, each of which gives a valid upper bound of M.

- By part (iii) of Lemma 3, S is affine in A_1. So a lower bound of S at some u ≤ u* and at ū is also a lower bound at u*. In the second part of the lemma S is nondecreasing in A_1 at A_2 = A_2*, so a value u ≤ u* alone is enough.
- S(A_1, ·) is linear between A_2* and ελ/y if A_2* < ελ/y. So lower bounds at A_2* and at max(A_2*, ελ/y) also give one at A_2†. If the coefficient D may be negative at the chosen u ≤ u*, the range z ≤ A_2 ≤ x+ε is used instead.
- The term with s_2 and the middle term of u* are bounded together as functions of q = s_2/r. The bound is convex and piecewise linear in q.

The two programs were written separately, with these results.

| Program | Rounding | Part of the domain | Boxes | Undecided |
|---|---|---|---|---|
| `c3_bb.c` | each result moved outward by at least one unit in the last place | first part | 93,285,983 | 0 |
| `c3_bb.c` | same | second part | 58,311 | 0 |
| `c3_second.cpp` | processor rounding mode set upward, lower ends stored with negative sign | first part, s_2 ≤ 3r | 7,694,890 | 0 |
| `c3_second.cpp` | same | first part, s_2 ≥ 3r | 8,466 | 0 |
| `c3_second.cpp` | same | second part, s_2 ≤ 3r | 24,072 | 0 |
| `c3_second.cpp` | same | second part, s_2 ≥ 3r | 1,379 | 0 |

They also differ in the parametrization (the second one uses q = s_2/r as a variable where s_2 ≤ 3r), in the enclosure of G and in the choice of the variable that is halved. This cross-check assumes IEEE double precision arithmetic and a correct compiler. No part of the proof is formalized in Lean. Numerically the largest value of M is about −0.018, so the margin is far larger than the rounding errors.

## 6. Order-only rules with samples

**Tail inequality.** E[W] = ∫_0^∞ Pr(W > t) dt for W ≥ 0. So a rule has ratio ρ if, for all laws and all t,

Pr(reward > t) ≥ ρ Pr(max(X_1,X_2,X_3) > t).   (5)

For order-only rules (5) is also necessary. If it fails at t for some laws, replace the values monotonically by values in (1,1+δ) above t and in (0,δ) below t. This does not change the behaviour of the rule, and the ratio tends to Pr(reward > t)/Pr(max > t) as δ → 0. "Above" always refers to the order of pairs (value, mark), so there are no ties.

**Description of the rules.** Averaging a rule over all relabellings of the three variables keeps (5). So a rule may be described as follows. Let w be the word of the labels of the 3k samples from the largest to the smallest, with the labels renamed by first appearance. For each of the six orders o the rule has

- λ(w,o) ≥ 0, the probability of choosing o, with Σ_o λ(w,o) = 1;
- z_1(w,o,p_1) ≥ 0, the probability of choosing o and accepting the first value when exactly p_1 samples lie above it;
- z_2(w,o,p_1,p_2) ≥ 0, the probability of choosing o, rejecting the first value and accepting the second one when moreover exactly p_2 of the samples and the first value lie above it, with z_1(w,o,p_1) + z_2(w,o,p_1,p_2) ≤ λ(w,o).

With the remaining probability the third value is accepted.

### 6.1 Lower bounds

**Proposition 5.** R_3(1) ≥ 92/125 and R_3(2) ≥ 387/500.

*Proof.* Draw N = 3 independent values of each label. Let u be the word of the nine labels from the top and c the number of values above t. Choose uniformly, for each label, one of its three values as the online value and k of the other two as samples. Let A(u,c) be the average over these choices of Pr(reward > t) − ρ·1{max > t}. Given u and c, the values of one label are exchangeable, so E A(u,c) is the difference of the two sides of (5).

A *type* σ is a word with one letter of each label, or with two letters of one label and one of each other label, together with a cut position; types are taken up to relabelling. Its slots are the gaps between consecutive letters and the two ends, the slot that contains the cut being split into the part above and the part below t. A *flag* is a pair (label, slot), where only labels with one letter in σ are used, so that two of their three values are not in σ. Draw the values of the type. If they form σ, let f be the vector whose entry at a flag is the conditional probability, given these values, that a fresh value of this label falls into this slot. For a positive definite matrix Q_σ,

E[1{σ} f^T Q_σ f] ≥ 0.   (6)

The product of two entries of f is the conditional probability that two further independent values fall into the two slots. So (6) is the expectation of a function of the type values and two further values, at most three of each label, and equals E B_σ(u,c), where B_σ(u,c) averages over the choices of these values among the nine. Let B be the sum of the B_σ, for types with two letters of one label averaged over the three choices of this label.

For c = 0 both A and B vanish: no value exceeds t, and for types with all letters below t only flags above t are used. For c ≥ 1 the program `code/verify_order3.py` checks, in rational arithmetic,

A(u,c) − B(u,c) ≥ 0 for all 280 words u up to relabelling and all c = 1, …, 9, that is, in 2520 cases.

Hence E A(u,c) ≥ E B(u,c) ≥ 0, which is (5). The rule and the 34 matrices Q_σ are in `code/cert3_k1.json` (k = 1, ρ = 92/125) and `code/cert3_k2.json` (k = 2, ρ = 387/500). The program also checks that the rule is feasible, that all 34 matrices are symmetric and positive definite (all leading minors are positive, by elimination in integers), and that types with cut 0 use only flags above t. The smallest value of A − B is about 1.12·10^(−4) for k = 1 and 2.85·10^(−5) for k = 2. ∎

### 6.2 Upper bounds

**Proposition 6.** R_3(1) < 0.7393 and R_3(2) < 0.7939.

*Proof.* A *block instance* is a finite list of disjoint intervals from the top to the bottom, each with a label and a mass, such that the masses of each label add up to 1, together with a value t between two intervals. A value of a label falls into an interval of this label with probability equal to its mass and is uniform there. Let I_1, …, I_m be block instances and y_1, …, y_m ≥ 0 rational weights with sum 1. If an order-only rule has ratio ρ, then (5) gives

ρ ≤ Σ_i y_i Pr_i(reward > t)/Pr_i(max > t).

After averaging over relabellings, the right side is a linear function of the numbers λ, z_1 and z_2, with rational coefficients. For fixed w and o, and λ(w,o) = 1, let a be the coefficient of λ, a(p_1) that of z_1 and a(p_1,p_2) that of z_2, where accepting the third value is the reference. The maximum over z_1 and z_2 is

a + Σ_{p_1} max(0, a(p_1), Σ_{p_2} max(0, a(p_1,p_2))),

because for each p_1 the expression is linear in z_1(w,o,p_1) once z_2 is chosen best. For each word w, the probability then goes to the order with the largest maximum. The sum over all w is an upper bound for ρ that holds for every order-only rule.

The program `code/verify_upper_order3.py` computes this sum in rational arithmetic.

- `code/upper3_k1.json`, 7 instances: the value is 0.73922028…, less than 0.7393.
- `code/upper3_k2.json`, 44 instances: the value is 0.79383138…, less than 0.7939. ∎

Propositions 5 and 6 prove Theorem 2. ∎

## 7. More than three variables

This section treats n ≥ 2 variables with known laws. As before, V(A) is the best value over all orders of the variables in A, with V(∅) = 0, and a set function v on the subsets of [n] = {1,…,n} is *monotone* if v(A) ≤ v(B) for A ⊆ B.

**Related work.** The rare huge value used below, called a premium, and a compactness argument for the constant appear in [773] (Lemma 3 and Proposition 6). Finite reductions indexed by subsets, for neighbouring quantities, are in [703] (Section 10.6), and a recursion over subsets for the optimal value is in [701] (Proposition 1.1). The formula for E(v) in Theorem 3 is not stated in the references read.

### 7.1 An exact finite reduction

Let v be a monotone set function with v(∅) = 0 and v([n]) = 1. For each i let T_i be the largest convex function on [0,1] with slopes in [0,1] and

T_i(v(A)) ≤ v(A∪{i}) for all A not containing i.   (7)

It exists as a pointwise supremum. Let r_i be the minimum of v(A∪{i}) − v(A) over these A, and put

E(v) = 1 + Σ_i r_i − ∫_0^1 Π_i T_i'(x) dx.

**Theorem 3.** For every n ≥ 2, 1/C_n = sup_v E(v), over all monotone v with v(∅) = 0 and v([n]) = 1. The supremum is attained.

So C_n is given by an optimization problem with 2^n − 2 real parameters: 6 for n = 3 and 14 for n = 4. In particular C_3 = 4/5 says that E(v) ≤ 5/4 for all v on the subsets of [3].

*Proof.* *The value at 1.* T_i(1) = 1 + r_i: slopes at most 1 give T_i(1) ≤ v(A∪{i}) + 1 − v(A) for all A, and x + r_i satisfies (7). So also T_i(x) ≥ x + r_i. For convex functions T_1, …, T_n on [0,1] with slopes in [0,1] put

Φ(T) = 1 + Σ_i (T_i(1) − 1) − ∫_0^1 Π_i T_i'(x) dx, so that E(v) = Φ(T) for the T_i of v.

*Monotonicity.* Φ does not decrease if one T_i is replaced by a larger function of this kind. Indeed P = Π_{j≠i} T_j' is nondecreasing with values in [0,1], and integration by parts gives

T_i(1) − ∫_0^1 T_i'P dx = T_i(1)(1 − P(1−)) + T_i(0)P(0+) + ∫_(0,1) T_i dP,

where all weights are nonnegative.

*Upper bound for E max.* Take laws with V([n]) = 1, which is a scaling, and let v = V. Let F_i be the distribution function of X_i and U_i(x) = E max(X_i,x) for x in [0,1]. This function is convex with slopes F_i, and U_i(V(A)) ≤ V(A∪{i}), since the left side is the value of opening i first and then using the best order of A. So U_i ≤ T_i. As 1 − ΠF_i ≤ Σ(1−F_i) above 1,

E max ≤ 1 − ∫_0^1 ΠF_i + Σ_i E(X_i−1)^+ = Φ(U) ≤ Φ(T) = E(V).

Hence every ratio is at least 1/sup_v E(v).

*Laws for a given v.* Let Z_i in [0,1] have distribution function T_i' (right derivative) on [0,1). For 0 < d < 1 let X_i be 1 + r_i/d with probability d and distributed as Z_i otherwise, independently for all i. For x in [0,1], E max(Z_i,x) = 1 − ∫_x^1 T_i' = T_i(x) − r_i, so E max(X_i,x) → T_i(x) as d → 0, uniformly in x. By (7), monotonicity and induction, T_{i_1}(T_{i_2}(…T_{i_m}(0)…)) ≤ v({i_1,…,i_m}) for distinct i_1,…,i_m. So the best order value has limit at most 1. Two values above 1 occur together with probability O(d²) and contribute O(d) to the mean, so E max → Σr_i + 1 − ∫_0^1 ΠT_i' = E(v). Hence C_n ≤ 1/E(v).

*The supremum is attained.* By duality, T_i(x) = max over s in [0,1] of s x + min_A (v(A∪{i}) − s v(A)). So T_i depends continuously on v. If convex functions converge, their derivatives converge almost everywhere, so E is continuous. The set of all v is compact. ∎

**The worst case.** We call the family of laws in the proof, for d → 0, the *limit law* of v. Among the maximizers of E take one with the smallest sum Σ_A v(A). Then v(A) is the best order value of the variables in A in the limit law, for every A.

*Proof.* Let V'(A) be the limits of these values. Then V' ≤ v, and V' is monotone with V'(∅) = 0. V'([n]) = 1, since otherwise the ratios for d → 0 would tend to V'([n])/E(v) < 1/E(v) = C_n. The functions T_i of v satisfy (7) for V', because T_i(V'(A)) is the value of opening i first and then using the best order of A. So the functions T_i of V' are at least as large, and E(V') ≥ E(v) by the monotonicity of Φ. Hence V' is a maximizer, and V' = v by the choice of v. ∎

The function T_i is piecewise linear with kinks only at the numbers v(A) with i not in A, and it has slope 1 to the right of v(A) if A attains r_i. So in this worst case each X_i takes only the value 0, the best order values V(A) of sets A of other variables, and one rare huge value (not needed if r_i = 0). The worst case is reached in the limit in which the huge value tends to infinity and its probability to 0. The theorem does not give a finite law that attains C_n.

### 7.2 Merging two variables

Consider now a *limit law with order values at most 1*: distribution functions F_1, …, F_n with F_i = 1 on [1,∞), numbers r_i ≥ 0 and T_i(x) = r_i + 1 − ∫_x^1 F_i for x in [0,1], T_i(x) = x + r_i for x ≥ 1, such that T_{i_1}(…T_{i_n}(0)…) ≤ 1 for all orders. As in Section 7.1 it is a limit of laws. Put E_n = 1 + Σr_i − ∫_0^1 ΠF_i and e_j(x) = T_j(x) − x, which is nonincreasing and nonnegative.

For i ≠ j let Y be the variable with T_Y(x) = T_i(T_j(x)). This function is convex with slope F_i(T_j(x))F_j(x), and T_Y(x) = x + r_i + r_j for x ≥ 1. So Y is again of the form above, with r_Y = r_i + r_j. Let E_merged be the number E_{n−1} of the family in which Y replaces the variables i and j.

**Theorem 4.** For n ≥ 3 and all i ≠ j the merged family again has order values at most 1, and

E_n ≤ E_merged + B_ij ≤ 1/C_{n−1} + B_ij,  B_ij = ∫_(0,1] e_j(u) Π_{k≠i,j} F_k(u−) dF_i(u).

*Proof.* An order of the merged family is an order of the n variables in which i comes directly before j. So its values are at most 1, and E_merged ≤ 1/C_{n−1}. Since the numbers r add up in the same way,

E_n − E_merged = ∫_0^1 [F_i(T_j(x)) − F_i(x)] F_j(x) Π_{k≠i,j}F_k(x) dx = ∫_(0,1] dF_i(u) ∫_{x<u≤T_j(x)} F_j(x) Π_{k≠i,j}F_k(x) dx.

There is no jump above 1, as F_i = 1 on [1,∞). For fixed u the inner set is empty or an interval from some x_0 to u with T_j(x_0) ≥ u. So the inner integral is at most

Π_{k≠i,j}F_k(u−)·(T_j(u) − T_j(x_0)) ≤ Π_{k≠i,j}F_k(u−)·(T_j(u) − u) = Π_{k≠i,j}F_k(u−)·e_j(u). ∎

**From general laws to limit laws.** Let laws with best order value 1 be given. Replace F_i by 1 on [1,∞) and put r_i = E(X_i−1)^+. This leaves every E max(X_i,x) with x in [0,1] unchanged. All arguments that occur in an order value are at most 1, so all order values stay the same. By the union bound above 1, E max ≤ E_n. So an upper bound for E_n gives a lower bound for the ratio.

**Corollary 7 (uses C_3 = 4/5, Theorem 1).** Let V be the best order value.

1. Let n = 4. If one variable takes only the value 0 and values at least V, and another variable never exceeds V, then the ratio is at least 4/5.
2. Let n ≥ 3. If n − 2 of the variables take only the values 0 and V, then the ratio is at least 4/5.

*Proof.* Scale to V = 1 and pass to the limit law.

1. Let i be the first variable and j the second. Then F_i is constant on [0,1), so dF_i on (0,1] is concentrated at 1, and e_j(1) = r_j = 0. So B_ij = 0 and E_4 ≤ 1/C_3 = 5/4.
2. For n = 3 this is Theorem 1. Let n ≥ 4 and let i and j be two of the n − 2 variables. As before B_ij = 0, so E_n ≤ E_merged. The merged variable is of the same type: r_Y = 0, and its distribution function F_i(T_j(x))F_j(x) is constant on [0,1). Indeed F_j is a constant p there. If p = 0 the product is 0. If p > 0 then T_j(x) = 1 − p + px lies in [0,1), where F_i is constant. So the merged family has n − 1 variables, of which n − 3 are of this type, and its order values are at most 1. Repeat until three variables are left. Then E_n ≤ E_3 ≤ 1/C_3 = 5/4. ∎

### 7.3 Four and more variables

Whether C_4 = 4/5 is open. By Theorem 3 it is equivalent to E(v) ≤ 5/4 for all monotone v on the subsets of [4] with v(∅) = 0 and v([4]) = 1. The value 4/5 is approached with four variables that all matter: let X_1, X_2, X_3 be 1 with probabilities p_1, p_2, p_3 > 0 and 0 otherwise, with (1−p_1)(1−p_2)(1−p_3) = 1/2, and let X_4 be 1/(2δ) with probability δ and 1/2 otherwise. As δ → 0 all 24 orders have value tending to 1, because the variables after X_4 have value at most 1/2, and E max → 1/2 + 1/2 + (1/2)(1/2) = 5/4.

Identical laws are a special case, so C_n is at most the best ratio for n identical laws. These i.i.d. constants follow from a recursion given in [773]: about 0.8012125 for n = 4, 0.7905410 for n = 5 and 0.7833350 for n = 6. So it is known that C_n < 4/5 from n = 5 on. The explicit i.i.d. example of [703] for n = 6 has ratio 0.790589; it is not the worst case. The exact values of C_n for n ≥ 5 are open here.

**Theorem 5.** Let n ≥ 2, let V be the best order value (optimal stopping along the best order), and suppose that for some i every X_j with j ≠ i satisfies X_j ≤ V almost surely. Then E max ≤ (5/4) V. In particular this holds when E X_i = V, because then X_j ≤ V for every j ≠ i (play j first and i second: E max(X_j, V) ≤ V).

*Proof.* Scale so that V = 1. Let T_i(t) = E max(X_i, t); it is nondecreasing and 1-Lipschitz. Let u be the best order value of the family {X_j : j ≠ i}, so u ≤ 1, and let M be the maximum of these variables.

(a) Inspect i first and then the others in their best order. After seeing X_i = x the gambler either stops at x or continues and gets u in expectation, independently of X_i, so this order has value at least E max(X_i, u) = T_i(u). Hence T_i(u) ≤ V = 1. Since T_i is nondecreasing and 1-Lipschitz, T_i(t) ≤ 1 + (t − u)^+ for all t ≥ 0. As M is independent of X_i, E max = E max(X_i, M) = E T_i(M) ≤ 1 + E (M − u)^+.

(b) Claim: E (M − u)^+ ≤ u(1 − u). If u = 1 both sides are 0 (M ≤ 1). Let u < 1, p_j = P(X_j > u), β_j = E (X_j − u)^+ / (1 − u) ≤ p_j (since X_j ≤ 1), Q_j = ∏_{k<j} (1 − p_k), Q = ∏_k (1 − p_k), where j runs over the variables other than i in a fixed order. The rule "stop at the first X_j > u" has value at most u, so u ≥ Σ_j Q_j E[X_j; X_j > u] = u(1 − Q) + (1 − u) Σ_j Q_j β_j, that is (1 − u) Σ_j Q_j β_j ≤ u Q. This forces Q > 0 (otherwise take the first j with p_j = 1: then Q_j > 0 and β_j > 0). Since Q_j / Q = ∏_{k ≥ j} (1 − p_k)^(−1) ≥ 1 / R_j with R_j = ∏_{k ≥ j} (1 − β_k), and β_j / R_j = 1/R_j − 1/R_{j+1}, dividing by Q gives (1 − u)(1/R − 1) ≤ u for R = R_1, that is R ≥ 1 − u. Put Y_j = (X_j − u)^+ / (1 − u) ∈ [0, 1]. Pointwise max_j Y_j ≤ 1 − ∏_j (1 − Y_j), so by independence E (M − u)^+ ≤ (1 − u)(1 − R) ≤ u(1 − u).

(c) E max ≤ 1 + u(1 − u) ≤ 5/4. ∎

### 7.4 At most four variables, one of them with mean close to the best order value

By Theorem 5 the ratio is at least 4/5 if E X_i = V for some i. For at most four variables this extends to a neighbourhood of that case.

**Theorem 6 (computer-assisted).** Let 2 ≤ n ≤ 4, let X_1, …, X_n be independent and nonnegative with 0 < E max < ∞, and let V be the best order value. If E X_i ≥ (23/25) V = 0.92 V for some i, then E max ≤ (5/4) V.

The proof does not use C_3 = 4/5. It covers only a part of the laws of four variables: nothing is said here about laws with E X_i < 0.92 V for all i, so the theorem does not determine C_4.

**Notation.** Scale so that V = 1. Fix i with E X_i ≥ 23/25 and put e = 1 − E X_i. As E X_i ≤ V = 1, 0 ≤ e ≤ 2/25. Add variables equal to 0 until there are exactly three variables besides X_i, and call these three X_1, X_2, X_3. This changes neither V nor E max. As before, V(A) is the best order value of the variables in A. It is monotone in A, so V(A) ≤ 1 for all A. Let M = max(X_1,X_2,X_3), let u ≤ 1 be the best order value of X_1, X_2, X_3, and let r = 1 − u. If u = 0 then M = 0 almost surely and E max = E X_i ≤ 1. So let u > 0. For j = 1, 2, 3 put

- q_j = Pr(X_j ≤ u), D_j = E[(1−X_j)^+; X_j > u], σ_j = E(X_j−1)^+,
- q̂_j = Π_{k≠j} q_k, W_j = E[X_j; X_j ≤ u]·q̂_j,
- Q = q_1q_2q_3, S = σ_1+σ_2+σ_3, Δ = E(M−u)^+.

As u ≤ 1, E[X_j; X_j > u] = 1 − q_j − D_j + σ_j. For an order o of 1, 2, 3 let Q^o_j be the product of q_k over all k before j in o, and let l(o) be the last label. For a set T of labels let Q^{o,T}_j be the product of q_k over all k in T before j in o, and let Q^T = Π_{k in T} q_k.

**Step 1: inequalities for all laws.** With L = E(1−M/u)^+,

E max ≤ 1 + Δ − eL and L ≥ max(0, Q − Σ_j W_j/u),   (8)

Δ ≤ r(1−Q) − Σ_j q̂_j D_j + S,   (9)

Σ_j Q^o_j (σ_j − D_j) + W_{l(o)} ≤ Q − r for every order o,   (10)

Σ_j Q^{o,T}_j σ_j − Σ_{j in T} Q^{o,T}_j D_j ≤ e Q^T for every order o and every T.   (11)

If u < 1, then with R = Π_j (q_j + D_j/r) also

S < 1, R ≥ r/(1−S) and Δ ≤ r(1−R) + S.   (12)

Moreover 0 ≤ D_j ≤ r(1−q_j), and S ≤ e, which is (11) for T = ∅.

*Proof of (8).* The function T_i(t) = E max(X_i,t) is convex, nondecreasing and 1-Lipschitz, and T_i(0) = 1 − e. Playing X_i first and then the other three in their best order gives T_i(u) ≤ 1. So T_i(t) ≤ 1 − e(1−t/u) for t in [0,u] by convexity, and T_i(t) ≤ 1 + t − u for t ≥ u. As M is independent of X_i, E max = E T_i(M) ≤ 1 + Δ − eL. All three X_j are at most u with probability Q, and there M ≤ X_1+X_2+X_3. So L ≥ Q − Σ_j W_j/u, and L ≥ 0 is clear.

*Proof of (9).* If exactly one X_j exceeds u, then M − u = r − (1−X_j)^+ + (X_j−1)^+. If two or more do, then M − u ≤ r + Σ_j (X_j−1)^+. If none does, (M−u)^+ = 0. Take expectations.

*Proof of (10).* Play X_1, X_2, X_3 in the order o, stop at the first X_j > u, and accept the last variable in any case. The value is Σ_j Q^o_j(1−q_j−D_j+σ_j) + W_{l(o)}, and it is at most u. As Σ_j Q^o_j(1−q_j) = 1 − Q, this is (10).

*Proof of (11).* Play the three variables in the order o and then X_i. Going backwards, let w = 1 − e after the three variables. At X_j let w' be the number obtained for the variables after X_j, and put

- w = q_j w' + 1 − q_j − D_j + σ_j if j is in T,
- w = w' + σ_j if j is not in T.

By induction w is at most the optimal value of this order from X_j on. At the end this is the equality w = E X_i. Let w' be at most the optimal value from the next variable on. That value is at most V(A) ≤ 1 for the set A of the remaining variables, so w' ≤ 1. If j is in T, stopping exactly if X_j > u gives at least w. If j is not in T, then (X_j−w')^+ ≥ (X_j−1)^+ because w' ≤ 1, so E max(X_j,w') = w' + E(X_j−w')^+ ≥ w' + σ_j = w. This proves the claim. So the first number w is at most 1. Written out, it is Q^T(1−e) + (1−Q^T) − Σ_{j in T} Q^{o,T}_j D_j + Σ_j Q^{o,T}_j σ_j, and this gives (11).

*Proof of (12).* Let β_j = E(min(X_j,1)−u)^+/r = 1 − q_j − D_j/r, so that R = Π_j(1−β_j), and let Q_j be the product of q_k over k < j. The rule "stop at the first X_j > u" has value u(1−Q) + Σ_j Q_j(rβ_j+σ_j) ≤ u, so Σ_j Q_j(rβ_j+σ_j) ≤ uQ. If Q = 0, the first j with q_j = 0 has Q_j > 0 and rβ_j + σ_j = E(X_j−u)^+ > 0, a contradiction. So Q > 0. Let R_j = Π_{k≥j}(1−β_k), with R_4 = 1. As 1 − β_k ≥ q_k, Q_j/Q ≥ 1/R_j ≥ 1. With β_j/R_j = 1/R_j − 1/R_{j+1}, division by Q gives r(1/R−1) + S ≤ u, that is r/R ≤ 1 − S. As r > 0, this gives S < 1 and R ≥ r/(1−S). Finally let Y_j = (min(X_j,1)−u)^+/r, which lies in [0,1]. Then (M−u)^+ ≤ r·max_j Y_j + Σ_j(X_j−1)^+ and max_j Y_j ≤ 1 − Π_j(1−Y_j). By independence Δ ≤ r(1−R) + S. ∎

**Step 2: three tests on a box.** By (8) it remains to show Δ − eL ≤ 1/4. This is a statement about the real parameters e, q_j, u, D_j, σ_j and W_j. By symmetry let q_1 ≤ q_2 ≤ q_3. Consider a box B of points (q_1,q_2,q_3,u) in [0,1]^4 and an interval [e_1,e_2] for e. Each of the following tests, if it succeeds, proves Δ − eL ≤ 1/4 for all laws with parameters in B and [e_1,e_2]. Write q^−, u^− and q^+, u^+ for the lower and upper ends of B, and r_1 = 1 − u^+, r_2 = 1 − u^−.

*(T) Tail.* For u < 1, (12) and 1/(1−S) ≥ 1+S give Δ ≤ r − r²(1+S) + S = u(1−u) + S u(2−u). For u = 1 this is Δ ≤ S, which holds by (9). As S ≤ e and u(1−u) = 1/4 − (u−1/2)², it is enough that e u(2−u) ≤ (u−1/2)² on B. If B lies on one side of u = 1/2 and has distance d from it, the test is e_2 u^+(2−u^+) ≤ d².

*(P) Polytope.* Let u^+ < 1 and b_j = D_j/r, so 0 ≤ b_j ≤ 1 − q_j. Dropping W in (10) and using Q^o_j ≥ q̂_{l(o)},

Σ_j Q^o_j b_j ≥ 1 − (Q − S q̂_{l(o)})/r for every order o.

Averaging the inequality Σ_j Q^o_j b_j ≥ 1 − (Q − Σ_j Q^o_jσ_j)/r over an order and its reverse, for which the product of the two numbers Q^o_j is q̂_j ≥ Q, gives by the inequality of arithmetic and geometric means the same lower bound with S√Q in place of S q̂_{l(o)}, and with the averaged coefficients on the left. Divide [0,e_2] into six equal intervals [S_0,S_1] for S. On each of them replace the coefficients on the left by their upper bounds at q^+, and the right sides by their lower bounds on B, in which Q, S, q̂_l and √Q are taken as Q(q^+), S_0, q̂_l(q^−) and a rational lower bound of √Q(q^−). With 0 ≤ b_j ≤ 1 − q_j^− this gives a polytope for (b_1,b_2,b_3). On it R ≥ Π_j(q_j^−+b_j). The logarithm of this product is concave, so its minimum is attained at a vertex. Let R_* be the larger of this minimum and r_1/(1−S_0). By (12) the test is r(1−R_*) + S_1 ≤ 1/4 for r = r_1 and r = r_2. If the polytope is empty, no law belongs to this interval.

*(D) Dual multipliers.* Take numbers y_{o,T} ≥ 0 for (11), λ_o ≥ 0 with Σ_o λ_o = 1 and ν_o for (10), and ρ ≥ 0. Let L_o = rλ_o + ν_o and θ = max(0, e−ρu), so 0 ≤ θ ≤ e. Suppose that on B

- L_o ≥ 0 for all o, and ρ + Σ_{o: l(o)=j} L_o ≥ e/u for all j,
- Σ_o L_o Q^o_j + Σ_{o,T} y_{o,T} Q^{o,T}_j ≥ 1 for all j,
- Σ_o L_o Q^o_j + Σ_{o, T∋j} y_{o,T} Q^{o,T}_j ≤ q̂_j for all j.

By (8), eL ≥ θL ≥ θQ − θΣ_jW_j/u. Add (9), L_o times (10) and y_{o,T} times (11). By the three conditions the terms with W_j, σ_j and D_j can be dropped; for W_j note that θ/u = max(0, e/u−ρ) ≤ Σ_{o: l(o)=j} L_o. As Σ_o L_o = r + Σ_o ν_o and r(1−Q) + r(Q−r) = ur,

Δ − eL ≤ ur + (Σ_o ν_o)(Q−r) − θQ + e Σ y_{o,T} Q^T

≤ 1/4 − (u−1/2)² + (Σ_o ν_o)(Q−r) + ρuQ + e(Σ y_{o,T} Q^T − Q),

since θ ≥ e − ρu. For any u_0 the term −(u−1/2)² is at most its tangent (u_0−1/2)² − 2(u_0−1/2)(u−1/2). So the test is

(u_0−1/2)² − 2(u_0−1/2)(u−1/2) + (Σ_o ν_o)(Q−r) + ρuQ + e(Σ y_{o,T} Q^T − Q) ≤ 0.

For fixed multipliers this is affine in e and in each of q_1, q_2, q_3, u, and so are the second and third conditions. So it is enough to check them at the corners of B and at the ends of [e_1,e_2]. The first condition is checked with e_2/u^− in place of e/u at both ends of the interval for u.

If e_1 = 0, take ρ = 0 and u_0 as the point of [u^−,u^+] nearest to 1/2. Treat the parts Q ≤ r and Q ≥ r of B separately, with all ν_o ≥ 0 on the first and all ν_o ≤ 0 on the second. Then the test holds for e = 0, because the tangent is at most 0 on B and (Σ_o ν_o)(Q−r) ≤ 0. So only e = e_2 has to be checked.

**Step 3: the subdivision.**

**Lemma 8 (verified in exact rational arithmetic).** For each of the four intervals [0, 1/20], [1/20, 3/50], [3/50, 7/100] and [7/100, 2/25] for e, the cube [0,1]^4 is a union of boxes on each of which one of the tests (T), (P), (D) succeeds or no point satisfies q_1 ≤ q_2 ≤ q_3.

The program `code/local/verify_local.py` proves this by bisection, starting from the whole cube. It uses floating-point linear programming only to propose the multipliers of (D). They are rounded to rational numbers, and every test that closes a box is made with integers and fractions. A box that passes no test is divided again, so an error in the floating-point part cannot lead to a wrong result. The program also checks that the volumes of the closed boxes add up to exactly 1. The boxes closed by (P) and (D) are

| e | (P) | (D) | together |
|---|---|---|---|
| [0, 1/20] | 5426 | 23,561 | 28,987 |
| [1/20, 3/50] | 7228 | 5117 | 12,345 |
| [3/50, 7/100] | 12,852 | 8165 | 21,017 |
| [7/100, 2/25] | 22,837 | 17,415 | 40,252 |
| all | 48,343 | 54,258 | 102,601 |

*Proof of Theorem 6.* The four intervals cover 0 ≤ e ≤ 2/25. By Lemma 8 and Step 2, Δ − eL ≤ 1/4, and (8) gives E max ≤ 5/4. ∎

So four laws with ratio below 4/5, if there are any, satisfy E X_i < 0.92 V for every i, and by Theorem 5 at least two of the variables exceed V with positive probability.

## 8. Files

The folder `code/` holds the programs and the data. Run the commands inside `code/`. The Python programs use rational arithmetic and only the standard library, except `local/verify_local.py`, which also needs numpy and scipy.

Lemma 4, exact verification, inside `code/exact/` (Python 3.9 or newer, standard library only; without the option `-O`):

```
python3 -I test_points.py 1000
N=4
seq 0 $((N-1)) | xargs -P $N -I{} python3 -I verify.py --shard {} --of $N --out certs
python3 -I check_cert.py certs/shard_*_of_$(printf %04d $N).json --all --points 2
```

N is the number of processes. The verification takes about seven minutes of computing time in total, and the certificates take about 46 MB. The first command is only a test of the bound at random points. The lemma is verified if every command ends with exit code 0 and the last line is

```
ALL 4352 CELLS COVERED, 328646 leaves: M <= -1/1000000 on the whole admissible set
```

Lemma 4, cross-check with interval arithmetic:

```
cc -O3 -ffp-contract=off c3_bb.c -o c3_bb -lm
./c3_bb 0
./c3_bb 1
clang++ -O2 -std=c++17 -frounding-math -ffp-contract=off c3_second.cpp -o c3_second
./c3_second 0 0 600
./c3_second 0 1 600
./c3_second 1 0 600
./c3_second 1 1 600
```

For `c3_bb` the argument 0 is the first part of the lemma and 1 the second. For `c3_second` the first argument is 0 for s_2 ≤ 3r and 1 for s_2 ≥ 3r, the second is 0 for the first part and 1 for the second part, and the third is a time limit in seconds. The first program takes about one minute on one core, the second about ten seconds. The outputs are in `c3_bb.log` and `c3_second.log`.

Theorem 2:

```
python verify_order3.py cert3_k1.json
python verify_order3.py cert3_k2.json
python verify_upper_order3.py upper3_k1.json
python verify_upper_order3.py upper3_k2.json
python verify_second.py upper3_k1.json upper3_k2.json cert3_k1.json cert3_k2.json
```

The last program is a second, separately written check of the same four files. The outputs are in `exact.log`.

Theorem 3: the file `code/further/setfn.py` contains functions that compute T_i, r_i and E(v) from a set function v, given as the list of the values v(A) for A = 0, …, 2^n − 1, where bit i of A stands for one variable. No proof depends on it.

Theorem 6, Lemma 8, inside `code/local/` (Python 3.9 or newer, numpy and scipy):

```
python3 -I verify_local.py
```

The full run takes about 18 minutes on one core. The lemma is verified if the program ends with exit code 0 and the last line is

```
ALL FOUR SLABS VERIFIED: e in [0, 2/25], 102601 far and dual boxes
```

Here "far" means closed by test (P) and "dual" closed by test (D).

A number 0, 1, 2 or 3 as argument selects one of the four intervals, so the four can also run at the same time. The argument 1 gives a complete check of the interval [1/20, 3/50] in about two minutes. The multipliers are computed again in each run and are not stored. With another version of scipy the number of boxes can differ slightly; the exact tests are the same. The output is in `verify_local.log`.
