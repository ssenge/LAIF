# Proofs: online learning of smooth functions for p and q between 1 and 2

## 1. Setting and results

Throughout, δ, ε ∈ (0,1), p = 1+δ and q = 1+ε. The number exp(1) = 2.718… is written exp(1), and log is the natural logarithm.

**Class.** For an absolutely continuous f: [0,1] → ℝ let J_q[f] = ∫₀¹ |f′|^q. The class F_q consists of all such f with J_q[f] ≤ 1.

**Game.** A learner A is a rule that maps the known pairs (x_0, f(x_0)), …, (x_{t−1}, f(x_{t−1})) and a new point x_t to a prediction ŷ_t ∈ ℝ. For f ∈ F_q and σ = (x_0, …, x_m) let L_p(A, f, σ) = Σ_{t=1}^{m} |ŷ_t − f(x_t)|^p. Trial 0 is not counted. Let L_p(A, F_q) be the supremum over f ∈ F_q and all finite σ, and opt_p(F_q) = inf_A L_p(A, F_q).

**Interpolation.** For a finite set S of points (u_1, v_1), …, (u_k, v_k) with u_1 < … < u_k let f_S be the function that is linear between neighbouring points, equal to v_1 left of u_1 and equal to v_k right of u_k. The learner LININT of [949] predicts ŷ_t = f_S(x_t), where S is the set of known points.

**Theorem A.** If δ ≤ ε, then L_p(LININT, F_q) ≤ 19 (δε)^(−1/2).

**Theorem B.** If δ ≤ ε, then opt_p(F_q) ≥ 0.038 (δε)^(−1/2).

**Theorem C.** For all δ, ε ∈ (0,1), opt_p(F_q) ≥ 1/(32ε).

**Theorem D.** If ε ≤ δ, then L_p(LININT, F_q) ≤ 8/ε.

Together: opt_{1+δ}(F_{1+ε}) = Θ((ε · min(δ, ε))^(−1/2)). For δ ≤ ε this is Theorems A and B, and for ε ≤ δ it is Theorems C and D.

**What is known.** The bound of Theorem D holds with 6/ε by the proof of Theorem 2.6 of [947] (see also Theorems 2.8 and 2.9); the proof below is included to keep the page self-contained. The order in Theorem C is known for all δ and ε: Theorem 2.2 of [948] gives opt_p(F_q) ≥ q / (p · 2^p · exp(1) · log 2 · (q−1)), with a better constant and also by bisection. Theorem C is a self-contained proof of this order, kept for completeness. For fixed ε the order δ^(−1/2) in Theorem B is Corollary 2.23 of [948]; the joint dependence on δ and ε is new, to our knowledge, and so is Theorem A for δ < ε. Lemma 1 is standard [948, 949]. For fixed ε the order δ^(−1/2) is also in [952] (Corollary 2.5). Lemma 4 is Lemma 2.5 of [947]; a proof for all exponents that are needed is given. Lemma 2 refines Lemma 2.3 of [947] by the factor a^(−ε) in case (1), with a different constant.

## 2. Lemmas

**Lemma 1 (energy and range).** Let f be absolutely continuous and let S be a finite set of points on its graph.

1. J_q[f_S] = Σ_i (u_{i+1} − u_i)^(1−q) |v_{i+1} − v_i|^q ≤ J_q[f].
2. If f ∈ F_q, then |f(x) − f(y)| ≤ 1 for all x, y, and Σ_i |v_{i+1} − v_i| ≤ 1.

*Proof.* On an interval of length ℓ on which f changes by w, Hölder's inequality gives |w| ≤ ∫|f′| ≤ ℓ^(1−1/q) (∫|f′|^q)^(1/q), so ∫|f′|^q ≥ ℓ^(1−q) |w|^q. This is the energy of the linear piece. Sum over the intervals. For part 2, both quantities are at most ∫₀¹|f′| ≤ J_q[f]^(1/q) ≤ 1. ∎

**Notation for one step.** Let S be nonempty, let x be a point of [0,1] that is not the first coordinate of a point of S, and let y be its value. Put c = y − f_S(x), the error of LININT up to sign. Let a > 0 be the distance from x to the nearest known point. If x lies between two neighbouring known points, let m be the slope of f_S there; if x lies outside the range of the known points, put m = 0. Let ΔJ = J_q[f_{S∪{(x,y)}}] − J_q[f_S].

**Lemma 2 (energy gain).** At least one of the following holds.

1. ΔJ ≥ (ε/4) |c|^q a^(−ε).
2. m ≠ 0 and ΔJ ≥ (ε/4) c² / (|m|^(2−q) a).

*Proof.* If x is outside the range of the known points, one linear piece of length a is added, on which f changes by c. So ΔJ = |c|^q a^(1−q) = |c|^q a^(−ε), and (1) holds.

Let x lie between two neighbouring known points, at distances a ≤ b from them. By reflection of [0,1] we may assume that the nearer one is on the left. The new slopes are m + c/a on the piece of length a and m − c/b on the piece of length b. If m = 0, then ΔJ = |c|^q (a^(1−q) + b^(1−q)) ≥ |c|^q a^(−ε), and (1) holds.

Let m ≠ 0, z = c/(ma) and B = b/a ≥ 1. Then ΔJ = |m|^q a G with

G = |1+z|^q + B |1 − z/B|^q − 1 − B.

The convex function |·|^q lies above its tangent at 1, so |1 − z/B|^q ≥ 1 − qz/B and

G ≥ φ(z) := |1+z|^q − 1 − qz.

We have φ(0) = φ′(0) = 0. The function φ′ is absolutely continuous with φ″(t) = q(q−1)|1+t|^(q−2) for t ≠ −1; the singularity at t = −1 is integrable, since q−2 > −1. Hence

φ(z) = q(q−1) ∫₀^z (z−t) |1+t|^(q−2) dt.

As q − 2 < 0, an upper bound M for |1+t| on the range of integration gives φ(z) ≥ (q(q−1)/2) z² M^(q−2) ≥ (ε/2) z² M^(q−2).

- 0 < z ≤ 1: M = 2 and 2^(q−2) ≥ 1/2, so φ(z) ≥ (ε/4) z².
- z ≥ 1: M = 1+z ≤ 2z, so φ(z) ≥ (ε/2) z² · 2^(q−2) z^(q−2) ≥ (ε/4) z^q.
- −1 ≤ z ≤ 0: M = 1, so φ(z) ≥ (ε/2) z².
- z ≤ −1: M = |z|, so φ(z) ≥ (ε/2) |z|^q.

If |z| ≥ 1, then ΔJ ≥ |m|^q a (ε/4) |c|^q / (|m| a)^q = (ε/4) |c|^q a^(−ε), which is (1). If |z| ≤ 1, then ΔJ ≥ |m|^q a (ε/4) c² / (m² a²) = (ε/4) c² / (|m|^(2−q) a), which is (2). ∎

**Notation for a sequence.** Let x_0, …, x_n be distinct points of [0,1] and f ∈ F_q. For i ≥ 1 let c_i, m_i and d_i be the values of c, m and a when x_i is added to the points x_0, …, x_{i−1} with their values under f. So d_i = min_{j<i} |x_i − x_j|.

**Lemma 3 (distances).** For every κ > 0, Σ_{i=1}^{n} d_i^(1+κ) ≤ 4 + 6/κ.

*Proof.* For j ≥ 0 let I_j be the set of i with 2^(−j−1) < d_i ≤ 2^(−j). Two points x_i, x_{i′} with i < i′ in I_j satisfy |x_i − x_{i′}| ≥ d_{i′} > 2^(−j−1). So I_j has at most 2^(j+1) + 1 ≤ 2^(j+2) elements, and

Σ_i d_i^(1+κ) ≤ Σ_{j≥0} 2^(j+2) 2^(−j(1+κ)) = 4 / (1 − 2^(−κ)).

With u = κ log 2, exp(u) ≥ 1+u gives 1/(1 − exp(−u)) ≤ 1 + 1/u. So the sum is at most 4 + 4/(κ log 2) ≤ 4 + 6/κ. ∎

**Lemma 4 (slopes).** For every η > 0, including η > 1, Σ_{i=1}^{n} |m_i| d_i^(1+η) ≤ 1/η. Moreover |m_i| d_i ≤ 1 for every i.

*Proof.* If m_i ≠ 0, then x_i lies in a gap of some length ℓ ≥ d_i between known points, and |m_i| ℓ is the difference of two values of f. By Lemma 1 it is at most 1. This is the last claim.

For a finite set S as in Section 1 let H_S = Σ_i |v_{i+1} − v_i| (1 − (u_{i+1} − u_i)^η), with H_S = 0 for a single point. All factors 1 − (·)^η are in [0,1], so 0 ≤ H_S ≤ Σ_i |v_{i+1} − v_i| ≤ 1 for points on the graph of f, by Lemma 1. We show that adding a point raises H_S by at least η |m| a^(1+η) in the notation for one step. The sum over all steps then gives the claim.

If x is outside the range of the known points, a nonnegative term is added and m = 0.

Let x lie between neighbours with values v and v′, at distances a ≤ b, and let ℓ = a+b, so |v′ − v| = |m| ℓ. The new value y enters through |y−v| w + |v′−y| w′ with weights w, w′ ≥ 0, which are 1 − a^η and 1 − b^η in some order. This is a convex, piecewise linear function of y with breakpoints v and v′ that does not decrease as y moves away from the interval between them, so its minimum is attained at y = v or y = v′. At these points the value is |m|ℓ(1 − b^η) or |m|ℓ(1 − a^η), and the first one is the smaller. The old term is |m|ℓ(1 − ℓ^η). So the increase of H_S is at least |m| ℓ (ℓ^η − b^η). With t = a/ℓ ∈ (0, 1/2] this equals |m| ℓ^(1+η) (1 − (1−t)^η), and it remains to show

1 − (1−t)^η ≥ η t^(1+η).

- η ≤ 1: Bernoulli's inequality (1−t)^η ≤ 1 − ηt gives 1 − (1−t)^η ≥ ηt ≥ η t^(1+η).
- η ≥ 1: (1−t)^η ≤ 1−t gives 1 − (1−t)^η ≥ t. Moreover η t^η ≤ η 2^(−η) ≤ 1/(exp(1) log 2) < 0.54, since η 2^(−η) is largest at η = 1/log 2. So t ≥ η t^(1+η). ∎

## 3. Upper bounds

Fix f ∈ F_q and σ. A repeated point costs LININT nothing and changes nothing, so let the points x_0, …, x_n be distinct. The loss of LININT is Σ_{i≥1} |c_i|^p.

Call i of type 1 if case (1) of Lemma 2 holds for step i, and of type 2 otherwise. The energy of a single point is 0, all energy gains are nonnegative by Lemma 2, and the final energy is at most J_q[f] ≤ 1 by Lemma 1. So

Σ_{type 1} |c_i|^q d_i^(−ε) ≤ 4/ε,  Σ_{type 2} c_i² / (|m_i|^(2−q) d_i) ≤ 4/ε,  (3.1)

and m_i ≠ 0 for all i of type 2.

**A common step for type 2.** Put

s = p/(2−p) = (1+δ)/(1−δ),  r = (2−q) s = (1−ε) s > 0,  T = Σ_{type 2} |m_i|^r d_i^s.

Write |c_i|^p = (c_i² / (|m_i|^(2−q) d_i))^(p/2) · (|m_i|^(2−q) d_i)^(p/2). Hölder's inequality with the exponents 2/p and 2/(2−p), and (3.1), give

Σ_{type 2} |c_i|^p ≤ (4/ε)^((1+δ)/2) T^((1−δ)/2).  (3.2)

Note that s − r = εs ≥ ε. If r ≥ 1, then |m_i| d_i ≤ 1 from Lemma 4 gives

|m_i|^r d_i^s = (|m_i| d_i)^(r−1) |m_i| d_i^(1+s−r) ≤ |m_i| d_i^(1+εs),

and Lemma 4 with η = εs gives

T ≤ 1/(εs) ≤ 1/ε if r ≥ 1.  (3.3)

The exponent εs may exceed 1; Lemma 4 covers this case.

### 3.1 Proof of Theorem A (δ ≤ ε)

**Type 1.** If δ = ε, then p = q, and d_i ≤ 1 and (3.1) give Σ_{type 1} |c_i|^p ≤ 4/ε = 4 (δε)^(−1/2).

If δ < ε, write |c_i|^p = (|c_i|^q d_i^(−ε))^(p/q) · d_i^(εp/q). Hölder's inequality with the exponents q/p and q/(q−p) gives

Σ_{type 1} |c_i|^p ≤ (4/ε)^(p/q) ( Σ_i d_i^(1+κ) )^((q−p)/q),  1+κ = εp/(q−p) = ε(1+δ)/(ε−δ),

so κ = δ(1+ε)/(ε−δ) > 0. By Lemma 3 the inner sum is at most 4 + 6(ε−δ)/(δ(1+ε)) ≤ 4 + 6ε/δ ≤ 10ε/δ. This number is at least 1, and the outer exponent is (ε−δ)/(1+ε) ≤ 1/2. Also (4/ε)^(p/q) ≤ 4/ε. Hence

Σ_{type 1} |c_i|^p ≤ (4/ε) (10ε/δ)^(1/2) = 4·√10 · (δε)^(−1/2).

This bound also holds for δ = ε.

**Type 2.** We show T ≤ 10/δ. If r ≥ 1, this follows from (3.3), since 1/ε ≤ 1/δ.

Let r < 1. Put η = (s−1)/2 = δ/(1−δ) ≥ δ, so that s = 1+2η. Write

|m_i|^r d_i^s = (|m_i| d_i^(1+η))^r · d_i^(s−(1+η)r).

Hölder's inequality with the exponents 1/r and 1/(1−r), and Lemma 4, give

T ≤ (1/η)^r ( Σ_i d_i^τ )^(1−r),  τ = (s − (1+η) r)/(1−r).

Here τ − 1 = (2η − ηr)/(1−r) = η(2−r)/(1−r) ≥ 2η ≥ 2δ. By Lemma 3 with κ = τ−1, Σ_i d_i^τ ≤ 4 + 6/(2δ) ≤ 10/δ. As 1/η ≤ 1/δ, we get T ≤ (1/δ)^r (10/δ)^(1−r) ≤ 10/δ.

Now (3.2) gives

Σ_{type 2} |c_i|^p ≤ (4/ε)^((1+δ)/2) (10/δ)^((1−δ)/2) = 4^((1+δ)/2) 10^((1−δ)/2) · (δ/ε)^(δ/2) · (δε)^(−1/2) ≤ √40 · (δε)^(−1/2),

because 4^(δ/2) ≤ 10^(δ/2) and δ ≤ ε.

**Sum.** 4·√10 + √40 = 6·√10 < 18.98, so the loss is at most 19 (δε)^(−1/2). ∎

### 3.2 Proof of Theorem D (ε ≤ δ)

First let δ = ε, that is p = q. Type 1 costs at most 4/ε, as in Section 3.1. For type 2 we have s = (1+ε)/(1−ε) and r = (1−ε)s = 1+ε > 1, so T ≤ 1/ε by (3.3). Then (3.2) gives

Σ_{type 2} |c_i|^q ≤ (4/ε)^((1+ε)/2) (1/ε)^((1−ε)/2) = 4^((1+ε)/2)/ε ≤ 4/ε.

So Σ_i |c_i|^(1+ε) ≤ 8/ε for every f ∈ F_q and every σ.

Now let ε ≤ δ. A prediction of LININT lies between the smallest and the largest known value of f. By Lemma 1 the range of f has length at most 1, so |c_i| ≤ 1 and |c_i|^(1+δ) ≤ |c_i|^(1+ε). Hence the loss is at most 8/ε. ∎

## 4. Lower bounds

**Adaptive answers.** In both proofs the values are chosen during the game, depending on the predictions of a fixed learner A. At the end, the interpolant f of all revealed points is a function in F_q that has all revealed values. The predictions of A are determined by the revealed pairs, so the same predictions occur when A plays against this fixed f and the fixed sequence σ. So the loss that is forced in the game is a lower bound for L_p(A, F_q).

If a prediction ŷ is followed by one of two possible values at distance 2w, then one of them has distance at least w from ŷ.

### 4.1 Proof of Theorem B (δ ≤ ε)

Let k = ⌊1/δ⌋, g = (δ/ε)^(1/2) ≤ 1 and m_0 = exp(−1/q).

**Strategy.** Reveal f(0) = 0 in trial 0 and then f(1) = m_0. In round j = 1, …, k there are 2^(j−1) intervals of length 2^(−(j−1)) between neighbouring known points. Ask for the midpoint of each of them. If the interval has slope s ≥ 0, the answer is the value of the linear interpolation at the midpoint, plus or minus g s 2^(−j), with the sign that gives the larger error. The error is at least g s 2^(−j). The two halves have length 2^(−j), so their slopes are s(1+g) and s(1−g) in some order. Both are nonnegative, so the strategy can continue.

**The function is in the class.** Whatever the signs are, round j multiplies the mean of (slope)^q over [0,1] by

((1+g)^q + (1−g)^q)/2 = 1 + Σ_{i≥1} C(q,2i) g^(2i),  C(q,2i) = q(q−1)(q−2)···(q−2i+1)/(2i)!.

For 1 < q < 2 the factors q and q−1 are positive and the other 2i−2 factors are negative, so C(q,2i) ≥ 0. For g = 1 the left side is 2^(q−1), so Σ_{i≥1} C(q,2i) = 2^ε − 1 ≤ ε by convexity of 2^ε on [0,1]. As g^(2i) ≤ g², the factor is at most 1 + εg² = 1+δ. At the end

J_q[f] ≤ m_0^q (1+δ)^k ≤ exp(−1) · exp(δk) ≤ 1.

**The loss.** In each round the mean slope over [0,1] stays equal to m_0. The function s ↦ s^p is convex, so by Jensen's inequality the loss in round j is at least

2^(j−1) (g m_0 2^(−j))^p = (1/2) g^p m_0^p 2^(−jδ) ≥ (1/4) g^p m_0^p,

because jδ ≤ kδ ≤ 1. As k ≥ 1/(2δ), the total loss is at least g^p m_0^p / (8δ). Here m_0^p = exp(−p/q) ≥ exp(−1), since p ≤ q. Moreover

g^p/δ = (δ/ε)^((1+δ)/2)/δ = (δ/ε)^(δ/2) (δε)^(−1/2), and (δ/ε)^(δ/2) ≥ δ^(δ/2) ≥ exp(−1/(2 exp(1))) > 0.83,

since δ log δ ≥ −1/exp(1). So the loss is at least (0.83 · exp(−1)/8) (δε)^(−1/2) ≥ 0.038 (δε)^(−1/2). ∎

### 4.2 Proof of Theorem C (all δ, ε)

The adversary is a bisection adversary, as in Theorem 2.2 of [948].

Let k = ⌊1/ε⌋ and h = 2^(−kε/q). As kε ≤ 1, h ≥ 2^(−1/q) ≥ 1/2.

**Strategy.** Reveal f(0) = 0 in trial 0 and then f(1) = h. Keep an interval [α, β] with f(α) = 0 and f(β) = h, at first [0,1]. In each of k rounds ask for the midpoint of [α, β] and answer 0 or h, whichever gives the larger error. The error is at least h/2. If the answer is 0, continue with the right half, otherwise with the left half.

**The function is in the class.** After k rounds the interpolant rises from 0 to h on one interval of length 2^(−k) and is constant elsewhere. So J_q[f] = h^q (2^(−k))^(1−q) = h^q 2^(kε) = 1.

**The loss.** It is at least k (h/2)^p ≥ (1/(2ε)) 4^(−p) ≥ 1/(32ε), since k ≥ 1/(2ε), h ≥ 1/2 and p < 2. ∎

**Remark (randomized learners).** Theorems B and C also hold for the expected loss of a randomized learner. Choose the signs in Section 4.1, or the answers 0 and h in Section 4.2, by independent fair coin flips. The function is then in the class for every outcome. By convexity of |·|^p, the expected value of |ŷ − value|^p is at least w^p for two equally likely values at distance 2w, whatever ŷ is. So the bounds hold on average over the functions, and hence for at least one pair of function and query sequence.

## 5. Numerical checks

The script [code/verify.py](code/verify.py) (Python standard library, a few seconds) tests the following in floating-point arithmetic; the output is in [code/verify.log](code/verify.log). The proofs above do not depend on it.

- Lemma 2: G ≥ (ε/4) min(z², |z|^q) at 400,000 random points; the smallest ratio G/(ε min(z², |z|^q)) found is 0.390, and 0.25 is needed.
- Lemma 4: the inequality 1 − (1−t)^η ≥ η t^(1+η) on a grid with η from 10^(−4) to 100.
- Theorems A to D: the explicit expressions before the last simplification, at 300,000 random pairs (δ, ε). Times (δε)^(1/2), the upper bound for δ ≤ ε is at most 10.4 and the lower bound at least 0.045. The factor per round in Section 4.1 is at most 1+δ.
- Simulated games: both adversaries against five learners (interpolation, left neighbour, random, noisy, constant). The energy stays at most 1, up to rounding, and the loss is at least the claimed one in every game.
- LININT against these adversaries and against 400 random functions in random query orders: the loss stays below the bounds of Theorems A and D, and the sums in Lemmas 3 and 4 stay below their bounds.

References [947] to [952] are in the root list of the repository.
