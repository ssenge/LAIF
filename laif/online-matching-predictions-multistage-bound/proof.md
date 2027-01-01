# Proofs: upper bounds on consistency for k-stage matching with predictions

The reference numbers are those of the reference list of the root README.

## 1. Setting and results

**Model.** Supplies with weights w_j > 0 are known in advance. Demands arrive in k ≥ 2 stages, and k is known. With each stage the edges of its demands are revealed, and the algorithm assigns these demands fractionally and irrevocably. Each demand gives out at most 1 and each supply receives at most 1 in total. The load of a supply is the amount it has received. The value of an assignment is Σ_j w_j · (load of j).

A prediction is a feasible matching of the final graph that is revealed stage by stage; in the last stage it is an optimal completion of its earlier part, and the algorithm does not receive it [1025]. ALG, PRD and OPT are the values of the algorithm, the prediction and an optimal matching. The algorithm is C-consistent if ALG ≥ C · PRD and R-robust if ALG ≥ R · OPT, for every instance and every prediction.

**Randomized algorithms.** If an algorithm uses random choices and the guarantees hold in expectation, replace each assigned amount by its expected value. The result is a deterministic fractional algorithm: it is feasible and has the same value, because the constraints and the value are linear, and the amounts of a stage depend only on what has been revealed. So we may assume that the algorithm is deterministic.

**Notation.** R_k = 1 − (1 − 1/k)^k. For an integer m ≥ 1 and y ∈ [0,1],

- l_m(y) = (1 − y/m)^m − (1 − y), so l_1 = 0 and l_2(y) = y²/4,
- l_m′(y) = 1 − (1 − y/m)^(m−1), which lies in [0,1),
- D_m(y) = 1 − y − l_m(y) = 2(1−y) − (1 − y/m)^m.

For m = ∞ read (1 − y/m)^m and (1 − y/m)^(m−1) as e^(−y). For R > 0 let h_{k,R}(y) = y(R−y)/D_{k−1}(y) and

U_k(R) = 1 − max_{0<y<R} h_{k,R}(y).

For 0 < y < R and s ≥ 0 let, with l = l_{k−1}(y),

a_{k,R}(y) = (R−y)/(1−R−l), F_{k,R}(y,s) = [a y + s(a(y−l) − (1−R)s)]/(1+a+s) with a = a_{k,R}(y),

V_k(R) = 1 − max_{0<y<R, s≥0} F_{k,R}(y,s).

Lemma 8 below shows that 1−R−l > 0 and that the maximum exists. For k = ∞ use l_∞.

**Theorem A.** Let k ≥ 2 and 0 < R ≤ R_k. If an algorithm for vertex-weighted k-stage fractional matching with predictions is R-robust and C-consistent, then C ≤ U_k(R).

**Theorem A′ (comparison).** U_2(R) = C_2(R) = 2(1−R)^(1/2) − (1−R) for 0 < R ≤ R_2. For k ≥ 3 and 0 < R ≤ R_k we have U_k(R) < C_2(R). Moreover U_{k+1}(R) < U_k(R) for all k ≥ 2 and 0 < R ≤ R_{k+1}.

**Theorem B.** Let k ≥ 3 and 0 < R ≤ R_k. If an algorithm for vertex-weighted k-stage fractional matching with predictions is R-robust and C-consistent, then C ≤ V_k(R). Moreover V_k(R) < U_k(R).

**Corollary (online).** Let 0 < R ≤ 1 − 1/e. If an online algorithm (demands arrive one by one, their number is unknown) is R-robust and C-consistent, then C ≤ V_∞(R). Moreover V_∞(R) < U_∞(R), where U_∞(R) = 1 − max_{0<y<R} y(R−y)/(2 − 2y − e^(−y)).

**What is known.** The bound C ≤ C_2(R) for all k ≥ 2 and online, and its tightness for k = 2, are due to [1026], as reported in [1025]. For online matching [1027] has a bound given by a linear program, and its construction uses two adversaries with a common beginning; the instances below have the same branching form. The value R_k is the optimal guarantee without predictions, due to [1028], as reported in [1025].

## 2. The instance with two types of supplies

Let m = k − 1. Fix weights α, β > 0, a rational number d ∈ [0,1), and an integer n ≥ 1 such that n(1−d)^(t−1) for t = 1, …, m and d·n(1−d)^(t−2) for t = 2, …, m are integers. If d = p/q, then n = q^(m−1) has this property.

There are n supplies of type A with weight α and n supplies of type B with weight β.

**Stage 1** (the same in both branches). There are n demands, each adjacent to all 2n supplies. The prediction matches them perfectly to A.

**Branch T (the prediction is right).** Stages 2, …, k−1 are empty. In stage k there are n demands, and each is adjacent to exactly one supply of B, a different one for each demand. The completion of the prediction matches them to B.

**Branch W (the prediction is wrong).** Put A_1 = A. For t = 2, …, k−1:

- stage t has d·|A_{t−1}| demands, each adjacent to all supplies in A_{t−1}, and the prediction for this stage is empty;
- a set D_t ⊆ A_{t−1} of size d·|A_{t−1}| is chosen uniformly at random, independently of everything before, and A_t = A_{t−1} \ D_t.

In stage k there are |A_{k−1}| demands, each adjacent to exactly one supply of A_{k−1}, a different one for each demand.

So |A_t| = n(1−d)^(t−1). The set D_t becomes visible to the algorithm only after stage t, when the edges of the next stage are revealed. For k = 2 there are no intermediate stages, and stage 2 has private demands for all of A.

**The predictions are admissible.** In branch T the prediction matches all supplies. In branch W it is the matching of stage 1 only. This is an optimal completion: all supplies of A are already matched, and no demand after stage 1 is adjacent to B. In both branches the prediction is integral.

**Empty stages.** If a model does not allow empty stages, add k−2 supplies of a small weight η > 0. In branch T each stage 2, …, k−1 then has one demand that is adjacent only to its own extra supply, and the prediction matches it. In branch W the extra supplies have no edges. In (1) below, ALG grows by at most (k−2)η and PRD does not decrease. With η → 0 the bounds below are unchanged.

## 3. The two inequalities

Fix an algorithm. Stage 1 is the same in both branches, so its loads after stage 1 are the same. Let x and y be the average loads after stage 1 on A and on B. There are only n demands, so x + y ≤ 1.

**Lemma 1 (branch T).** If the algorithm is C-consistent and α + β = 1, then C ≤ 1 − α·y.

*Proof.* PRD = nα + nβ = n. The supplies of A receive nothing after stage 1, and those of B end with load at most 1. So

ALG ≤ n·α·x + n·β ≤ n(α(1−y) + β) = n(1 − α·y). (1)

Now C · n ≤ ALG. ∎

For branch W define

Λ_d(y) = Σ_{t=2}^{k−1} (1−d)^(t−2) · d · (y − (t−1)d).

This is a linear function of y.

**Lemma 2 (branch W).** If the algorithm is R-robust, then R(α+β) ≤ β·y + α(1 − Λ_d(y)).

*Proof.* The matching that assigns stage 1 to B, stage t to D_t for t = 2, …, k−1, and stage k to A_{k−1} fills all supplies. So OPT = n(α+β) for every outcome of the random sets, and ALG ≥ R·n(α+β) for every outcome. Hence E[ALG] ≥ R·n(α+β).

For t = 1, …, k−1 let X_t be the expected value of the average load over the supplies in A_{t−1} after stage t, with A_0 = A. So X_1 = x. Let t ≥ 2.

- The loads after stage t−1 are determined by A_1, …, A_{t−2} (for t = 2 they are fixed). Given these sets, A_{t−1} is a uniformly random subset of A_{t−2} of fixed size (for t = 2 it is all of A). So the expected average over A_{t−1} of the loads after stage t−1 is X_{t−1}.
- Stage t has d·|A_{t−1}| demands. So it raises the average load over A_{t−1} by at most d.

Therefore X_t ≤ X_{t−1} + d, and X_t ≤ x + (t−1)d ≤ 1 − y + (t−1)d.

The supplies in D_t have no edges after stage t, so they keep their load after stage t. This load is determined by A_1, …, A_{t−1}, and D_t is a uniformly random subset of A_{t−1} of fixed size. So the expected average of the final loads over D_t is X_t. As |D_t| = n(1−d)^(t−2) d, the expected free capacity left on A is at least

Σ_{t=2}^{k−1} n(1−d)^(t−2) d (1 − X_t) ≥ n Σ_{t=2}^{k−1} (1−d)^(t−2) d (y − (t−1)d) = n·Λ_d(y).

The supplies of B receive nothing after stage 1. So R·n(α+β) ≤ E[ALG] ≤ n·β·y + n·α(1 − Λ_d(y)). ∎

No symmetry of the algorithm is assumed: only averages occur, and they enter linearly.

**Lemma 3 (the loss for d = y_0/m).** Let y_0 ∈ [0,1] and d = y_0/m < 1. Then for all y

Λ_d(y) = l_m(y_0) + l_m′(y_0)(y − y_0).

*Proof.* The function Λ_d is linear with slope Σ_{t=2}^{m} (1−d)^(t−2) d = 1 − (1−d)^(m−1) = l_m′(y_0). It remains to compute its value at y_0 = m·d. With i = t − 1,

Λ_d(m·d) = d² S_m, S_m = Σ_{i=1}^{m−1} (1−d)^(i−1) (m−i).

For fixed d we show d² S_m = (1−d)^m − 1 + m·d by induction on m. For m = 1 both sides are 0. The left side grows from m to m+1 by d² Σ_{i=1}^{m} (1−d)^(i−1) = d(1 − (1−d)^m), and the right side by (1−d)^(m+1) − (1−d)^m + d = d(1 − (1−d)^m). Since (1−d)^m − 1 + m·d = l_m(y_0), the claim follows. ∎

## 4. Proof of Theorem A

**Lemma 4 (sign of D).** Let k ≥ 2, m = k−1 and 0 < R ≤ R_k. Then D_m > 0 on [0,R]. The same holds for m = ∞ and 0 < R ≤ 1 − 1/e.

*Proof.* D_m′(y) = −2 + (1 − y/m)^(m−1) ≤ −1, so D_m is decreasing, and it suffices to show D_m(R_k) > 0. For k = 2 we have D_1(R_2) = 1 − R_2 = 1/4. Let k ≥ 3. The sequence (1 − 1/k)^k is increasing with limit 1/e. So 1 − R_k = (1 − 1/k)^k ≥ (2/3)³ = 8/27, and R_k ≥ 1 − 1/e. With 1 − t ≤ e^(−t),

D_m(R_k) = 2(1−R_k) − (1 − R_k/m)^m ≥ 16/27 − e^(−R_k) ≥ 16/27 − e^(−(1−1/e)) > 0.592 − 0.532 > 0.

For m = ∞, D_∞′(y) = −2 + e^(−y) < 0 and D_∞(1 − 1/e) = 2/e − e^(−(1−1/e)) > 0.735 − 0.532 > 0. ∎

**Lemma 5 (one value of y_0).** Let y_0 be a rational number in (0,R), m = k−1, α = (R − y_0)/D_m(y_0) and β = 1 − α. If α·(1 + l_m′(y_0)) < 1, then C ≤ 1 − α·y_0 for every R-robust and C-consistent algorithm.

*Proof.* We have α > 0 by Lemma 4, and α < 1 by the assumption, since l_m′ ≥ 0. Use the instance of Section 2 with these weights, with d = y_0/m, which is rational and less than 1, and with a suitable n. By the choice of α,

β·y_0 + α(1 − l_m(y_0)) = y_0 + α(1 − y_0 − l_m(y_0)) = y_0 + α·D_m(y_0) = R.

Lemmas 2 and 3 give

R ≤ β·y + α(1 − l_m(y_0) − l_m′(y_0)(y − y_0)) = R + (β − α·l_m′(y_0))(y − y_0).

The factor β − α·l_m′(y_0) = 1 − α(1 + l_m′(y_0)) is positive. So y ≥ y_0, and Lemma 1 gives C ≤ 1 − α·y ≤ 1 − α·y_0. ∎

The instance depends only on k, R and y_0 and not on the algorithm. The order of choices is therefore correct: first the instance, then the algorithm with its value of y.

**Proof of Theorem A.** By Lemma 4 the function h(y) = y(R−y)/D_m(y) is smooth on [0,R]. It is 0 at both ends and positive between them. So it has a maximizer y* in (0,R), and h′(y*) = 0. Write h(y) = y·α(y) with α(y) = (R−y)/D_m(y). Then α(y*) + y*·α′(y*) = 0, so α′(y*) = −α(y*)/y* < 0. On the other hand D_m′ = −1 − l_m′ gives

α′ = (−D_m − (R−y)D_m′)/D_m² = (α·(1 + l_m′) − 1)/D_m. (2)

As D_m(y*) > 0, it follows that α(y*)(1 + l_m′(y*)) < 1. By continuity α(y)(1 + l_m′(y)) < 1 for all y close to y*. Take rational y_0 → y*. Lemma 5 gives C ≤ 1 − h(y_0) for each of them, and h is continuous, so C ≤ 1 − h(y*) = U_k(R). ∎

**Remark (the schedule is optimal).** Allow a different fraction d_t in each stage, and let L_m(y) be the largest value of the corresponding sum over all schedules with m−1 drops. Then L_1 = 0, and splitting off the first drop gives

L_m(y) = max_{0≤d≤y} [d(y−d) + (1−d) L_{m−1}(y−d)].

By induction L_m = l_m on [0,1]. Indeed, with L_{m−1} = l_{m−1} the bracket equals

−(1−y) + (1−d)(1 − (y−d)/(m−1))^(m−1).

The product has m nonnegative factors with sum m − y. By the inequality of arithmetic and geometric means it is at most (1 − y/m)^m, with equality for d = y/m. The next stage then has y − d = y(m−1)/m and m−1 in place of m, which gives the same fraction y/m again. So the constant fraction in Section 2 is the best schedule for this instance. The restriction d ≤ y loses nothing: if the first drop is larger than y, then no term of the sum is positive, while the schedule without drops has value 0.

**Remark (no predictions).** The same threat on A alone, with drops of the fraction 1/k in each of the stages 1, …, k−1 and all loads 0 at the start, has loss l_k(1) = (1 − 1/k)^k by Lemma 3 with m = k and y_0 = 1. So no algorithm is better than 1 − l_k(1) = R_k, in agreement with the optimal value of [1028], as reported in [1025].

## 5. Proof of Theorem A′

**The case k = 2.** Here l_1 = 0 and D_1(y) = 1 − y. Put t = 1 − y and σ = (1−R)^(1/2). Then R − y = t − σ², and

y(R−y)/(1−y) = (1−t)(t−σ²)/t = 1 + σ² − t − σ²/t ≤ 1 + σ² − 2σ = (1−σ)²,

with equality exactly for t = σ, that is, for y_1 = 1 − (1−R)^(1/2). This value lies in (0,R), because 1−R < (1−R)^(1/2) < 1. So U_2(R) = 1 − (1−σ)² = 2σ − σ² = C_2(R).

**Strict improvement.** Let k ≥ 3 and 0 < R ≤ R_k. For y ∈ (0,1) and m ≥ 2, Bernoulli's inequality is strict: (1 − y/m)^m > 1 − y. So l_{k−1}(y_1) > 0, and by Lemma 4

0 < D_{k−1}(y_1) = 1 − y_1 − l_{k−1}(y_1) < 1 − y_1.

Therefore max_y h_{k,R}(y) ≥ h_{k,R}(y_1) > y_1(R−y_1)/(1−y_1) = 1 − C_2(R), and U_k(R) < C_2(R).

**Monotonicity in k.** For y ∈ (0,1) the inequality of arithmetic and geometric means for m factors 1 − y/m and one factor 1 gives (1 − y/m)^m < (1 − y/(m+1))^(m+1). So l_{m+1} > l_m on (0,1). Let 0 < R ≤ R_{k+1}. Since R_{k+1} < R_k, both bounds are defined, and D_k > 0 on [0,R] by Lemma 4. Hence h_{k+1,R} > h_{k,R} on (0,R). At a maximizer of h_{k,R} this gives U_{k+1}(R) < U_k(R). ∎

**Size of the improvement for small R.** Let k ≥ 3 be fixed and R → 0. For y ∈ (0,R),

h_{k,R}(y) − h_{2,R}(y) = y(R−y) l_{k−1}(y) / ((1−y) D_{k−1}(y)),

and l_{k−1}(y) is of order y². The maximum of this difference over y is an upper bound for C_2(R) − U_k(R), and its value at y_1, where y_1/R → 1/2, is a lower bound. Both are of order R^4.

## 6. The instance with three types of supplies

Let k ≥ 3 and m = k − 1. Fix weights a > 0 and s ≥ 0, a rational number d ∈ (0,1), and n as in Section 2. There are n supplies of type A with weight a, n supplies of type B with weight 1, and n supplies of type S with weight s. For s = 0 the supplies S are left out, together with all edges to them, and the prediction for stage 2 of the truth branch is empty. All supplies and weights are the same in the three branches below.

**Stage 1** (the same in all branches). There are n demands, each adjacent to all supplies of A and B. The prediction matches them perfectly to A.

**Truth.** Stage 2 has n demands, each adjacent to all supplies of B and S, and the prediction matches them perfectly to S. Stages 3, …, k−1 are empty. Stage k has n demands, each adjacent to exactly one supply of B, a different one for each demand, and the prediction matches them to B.

**Second threat.** Stages 1 to k−1 are the same as in the truth branch, with the same predictions. Stage k has n demands, each adjacent to exactly one supply of S, a different one for each demand, and the prediction for this stage is empty.

**First threat.** After stage 1 the instance continues as in branch W of Section 2: demands on A only, random drops with the fraction d in stages 2, …, k−1, and private demands for A_{k−1} in stage k. The predictions after stage 1 are empty. The supplies S have no edges.

**The predictions are admissible.** In the truth branch the prediction matches all supplies. In the second threat all supplies of S are already matched by the prediction when stage k arrives, so the empty completion is optimal. In the first threat all supplies of A are already matched after stage 1, and no later demand is adjacent to B or S, so the empty completion is optimal.

Fix an algorithm. Let Y be the average load on B after stage 1. In the truth branch and in the second threat let U be the average load that B receives in stage 2. Since the first k−1 stages of these two branches are the same, both have the same Y and U. The first threat has the same Y.

**Lemma 6 (three inequalities).** Let the algorithm be R-robust and C-consistent. Then

- (truth) (1 − C)(1+a+s) ≥ a·Y + s·U,
- (second threat, for s > 0) (1−a)Y + U ≥ R(1+a+s) − a − s,
- (first threat) Y + a(1 − Λ_d(Y)) ≥ R(1+a).

*Proof.* Stage 1 has n demands, so the average load on A after stage 1 is at most 1 − Y. Stage 2 has n demands, so in the truth branch and in the second threat the average load on S after stage 2 is at most 1 − U.

Truth: PRD = n(1+a+s). The supplies A and S receive nothing after stage 2, and those of B end with load at most 1. So C(1+a+s) ≤ ALG/n ≤ a(1−Y) + 1 + s(1−U).

Second threat: the matching that assigns stage 1 to A, stage 2 to B and stage k to S fills all supplies, so OPT = n(1+a+s). The supplies of B end with average load Y + U, those of A with at most 1 − Y, and those of S with at most 1. So R(1+a+s) ≤ ALG/n ≤ a(1−Y) + Y + U + s.

First threat: the supplies S have no edges and contribute nothing to ALG or OPT. So Lemma 2 applies with α = a and β = 1. ∎

**Empty stages.** For k ≥ 4 the stages 3, …, k−1 are empty in the truth branch and in the second threat. If a model does not allow this, add k−3 supplies of weight η > 0, each with one private, predicted demand in one of these stages; in the first threat they have no edges. Then ALG, OPT and PRD change by at most (k−3)η. The bound of Lemma 7 changes by a term that tends to 0 with η, uniformly over all algorithms, so η → 0 gives the same bound.

**Lemma 7 (general bound).** Let k ≥ 3, m = k−1, 0 < R ≤ 1, a > 0 and s ≥ 0 with s(1−a) ≤ a. Let y ∈ (0,1) be rational with a·l_m′(y) < 1. Put

Y_0 = [R(1+a) − a(1 − l_m(y) + y·l_m′(y))]/(1 − a·l_m′(y)), U_0 = R(1+a+s) − a − s − (1−a)Y_0.

Then every R-robust and C-consistent k-stage algorithm has C ≤ 1 − (a·Y_0 + s·U_0)/(1+a+s).

*Proof.* Use the instance above with d = y/m and a suitable finite n, for example n = q^(k−2) if d = p/q. It does not depend on the algorithm. By Lemma 3 the first threat gives

Y + a(1 − l_m(y) − l_m′(y)(Y − y)) ≥ R(1+a),

that is, (1 − a·l_m′(y))·Y ≥ (1 − a·l_m′(y))·Y_0, and so Y ≥ Y_0. The second threat, multiplied by s ≥ 0, gives

a·Y + s·U ≥ (a − s(1−a))·Y + s(R(1+a+s) − a − s).

The coefficient a − s(1−a) is nonnegative, so the right side is at least its value at Y = Y_0, which is a·Y_0 + s·U_0. Now use the truth inequality. ∎

For rational y the bound is exact and needs only a finite instance. The weights a and s may be any real numbers.

## 7. The choice of the weights

In this section either k ≥ 3, m = k−1 and 0 < R ≤ R_k, or m = ∞ and 0 < R ≤ 1 − 1/e. Write l = l_m(y), l′ = l_m′(y) and a = a(y) = (R−y)/(1−R−l). Let F(y,s) be the function of Section 1.

For this a we have y + a(1−l) = R(1+a), because this is equivalent to a(1−R−l) = R − y. If k is finite, a > 0 and a·l′ < 1, this gives in Lemma 7

Y_0 = y, U_0 = a(y−l) − (1−R)s. (3)

Indeed, R(1+a) − a(1−l+y·l′) = y(1 − a·l′), and U_0 = y + a(1−l) + Rs − a − s − (1−a)y = a(y−l) − (1−R)s. So the bound of Lemma 7 is C ≤ 1 − F(y,s).

**Lemma 8 (side conditions).**

- (i) On [0,R] we have l ≤ y²/2, l′ ≤ y and 1−R−l > 0. For 0 < y < R we have a > 0 and a·l′ < 1.
- (ii) For fixed y ∈ (0,R) the function s ↦ F(y,s) on [0,∞) has a unique maximizer s*(y). If a·y > (1+a)l, then

  s*(y) = −(1+a) + ( (1+a)² + a(a·y − (1+a)l)/(1−R) )^(1/2) > 0,

  and otherwise s*(y) = 0. In the first case F(y,s*(y)) = a(y−l) − 2(1−R)s*(y).
- (iii) s*(y)(1−a) ≤ a for all y ∈ (0,R).
- (iv) The maximum of F over 0 < y < R and s ≥ 0 exists.

*Proof.* (i) We have (1 − y/m)^m ≤ e^(−y) ≤ 1 − y + y²/2, so l ≤ y²/2. By Bernoulli's inequality l′ = 1 − (1 − y/m)^(m−1) ≤ (m−1)y/m ≤ y, and for m = ∞, l′ = 1 − e^(−y) ≤ y. Since R_k decreases in k and 1 − 1/e < 19/27, we have R ≤ R_3 = 19/27 < 3^(1/2) − 1 in all cases. So R² + 2R − 2 < 0, that is, R² < 2(1−R). The quadratic polynomial y²/2 − Ry + 1 − R therefore has no real zero and is positive for all y. This says

y(R−y) < 1 − R − y²/2.

For y ∈ [0,R] the left side is nonnegative, so 1−R−l ≥ 1−R−y²/2 > 0. For 0 < y < R it follows that a > 0 and a·l′ ≤ y(R−y)/(1−R−y²/2) < 1.

(ii) Write M = 1 + a and N(s) = a·y + a(y−l)s − (1−R)s², so F = N/(M+s). The derivative of F in s has the sign of

N′(s)(M+s) − N(s) = a(y−l)M − a·y − 2(1−R)M·s − (1−R)s².

This is strictly decreasing for s ≥ 0, and its value at s = 0 is a(a·y − (1+a)l). If this value is positive, the unique positive zero is the stated root, and it is the maximizer. Otherwise the maximizer is 0. At a positive maximizer F = N/(M+s) = N′(s) = a(y−l) − 2(1−R)s.

(iii) Only a < 1 and s = s*(y) > 0 need a proof. The equation for the zero gives 2(1−R)M·s ≤ a(a·y − (1+a)l) ≤ a²y. With a(1−a) ≤ 1/4, M ≥ 1, and y/(1−R) < R/(1−R) ≤ 19/8,

s(1−a)/a ≤ a(1−a)·y/(2(1−R)M) ≤ (1/4)·(19/16) < 1.

(iv) By (i) the functions l and a(y) are continuous on [0,R], and so is s*(y) if it is defined at the ends by the same formula. At y = 0 we have l = 0, and at y = R we have a = 0; in both cases a(a·y − (1+a)l) ≤ 0, so s* = 0 and F(y,s*(y)) = a·y/(1+a) = 0. So y ↦ F(y,s*(y)) is continuous on [0,R] and 0 at both ends. It is positive inside, since F(y,s*(y)) ≥ F(y,0) = a·y/(1+a) > 0. So it has a maximizer in (0,R). ∎

## 8. Proof of Theorem B

**The bound.** Let y° ∈ (0,R) be a maximizer of y ↦ F(y,s*(y)), so V_k(R) = 1 − F(y°,s*(y°)). For every rational y ∈ (0,R), Lemma 8 (i) and (iii) show that a = a(y) and s = s*(y) satisfy the conditions of Lemma 7. By (3) every R-robust and C-consistent algorithm has C ≤ 1 − F(y,s*(y)). If y° is rational, take y = y°. If not, take rational y → y°; since F(y,s*(y)) is continuous in y, again C ≤ 1 − F(y°,s*(y°)) = V_k(R).

**Relation to Theorem A.** For s = 0 put α = a/(1+a). Since 1 + a = (1−y−l)/(1−R−l), we have α = (R−y)/(1−y−l) = (R−y)/D_m(y), the weight of Section 4, and F(y,0) = α·y = h_{k,R}(y). So the choice s = 0 gives U_k(R), and V_k(R) ≤ U_k(R).

**Strict inequality.** Let y* ∈ (0,R) be a maximizer of h = h_{k,R}, as in the proof of Theorem A, and let α, l and l′ be taken at y*. We show α·y* > l. Then a·y* > (1+a)l, and Lemma 8 (ii) gives s*(y*) > 0 and

max F ≥ F(y*,s*(y*)) > F(y*,0) = h(y*) = 1 − U_k(R),

that is, V_k(R) < U_k(R).

The condition h′(y*) = 0 reads α + y*·α′ = 0. With (2) and D_m = 1 − y* − l this becomes

0 = α(1 − y* − l) + y*(α(1 + l′) − 1) = α(1 + y*·l′ − l) − y*.

So 1 + y*·l′ − l = y*/α > 0 and α = y*/(1 + y*·l′ − l). Hence α·y* > l is equivalent to

(y*)² > l·(1 + y*·l′ − l).

Now l > 0 because m ≥ 2, and l ≤ (y*)²/2 and l′ ≤ y* < 1 by Lemma 8 (i). So 1 + y*·l′ − l < 1 + (y*)² < 2, and l·(1 + y*·l′ − l) < 2l ≤ (y*)². ∎

## 9. Proof of the corollary (online)

Let an online algorithm be R-robust and C-consistent with 0 < R ≤ 1 − 1/e, and let k ≥ 3.

**Simulation.** Build a k-stage algorithm as follows. In each stage, present the demands of the stage one by one, in any order, to the online algorithm, each with its predicted assignment, and copy the assignments. In the last stage the whole graph is known. So the k-stage algorithm can compute an optimal completion of the prediction by itself and use it as the prediction for the demands of this stage. If the earlier predictions are integral, it can choose an integral completion. All optimal completions have the same value, so PRD does not depend on this choice. ALG, PRD and OPT are the same as for the online algorithm on the sequence of all demands. So the k-stage algorithm is R-robust and C-consistent.

**Limit.** We have R ≤ 1 − 1/e < R_k. So Theorem B gives C ≤ 1 − F_{k,R}(y,s) for all y ∈ (0,R), all s ≥ 0 and all k ≥ 3. Fix y and s. For k → ∞ we have l_{k−1}(y) → l_∞(y), and 1−R−l_∞(y) > 0 by Lemma 8 (i). So F_{k,R}(y,s) → F_{∞,R}(y,s), and C ≤ 1 − F_{∞,R}(y,s). Take the maximum over y and s, which exists by Lemma 8 (iv). This gives C ≤ V_∞(R).

**Strict inequality.** By Lemma 4 the function h_{∞,R} has a maximizer in (0,R), and formula (2) holds for m = ∞ as well, since l_∞′(y) = 1 − e^(−y). So the argument at the end of Section 8 applies with l_∞, which is positive on (0,1), and gives V_∞(R) < U_∞(R). ∎

As l_∞ > l_m on (0,1) for every finite m, the bound U_∞(R) is smaller than U_k(R) for every k. In particular V_∞(R) < U_∞(R) < C_2(R).

## 10. Exact bounds for k = 3 and R = 3/5

For k = 3 we have m = 2, l_2(y) = y²/4, l_2′(y) = y/2 and D_2(y) = 1 − y − y²/4. There is one drop, with d = y/2.

**Ten supplies.** Take y_0 = 2/5 in Lemma 5. Then d = 1/5, D_2(y_0) = 14/25, α = (1/5)/(14/25) = 5/14 and β = 9/14. The condition of Lemma 5 holds: α(1 + y_0/2) = (5/14)(6/5) = 3/7 < 1. With n = 5 the sizes are integers. So

C ≤ 1 − (5/14)(2/5) = 6/7 = 0.857142….

This is smaller than C_2(3/5) = 2(2/5)^(1/2) − 2/5 = 0.864911…, since (6/7 + 2/5)² = (44/35)² = 1936/1225 < 8/5.

**Fifteen supplies.** Take y = 2/5, a = 3/5 and s = 2/25 in Lemma 7. Here a is a free choice and not a(2/5) = 5/9. Again d = 1/5 and n = 5, so there are five supplies of each type, and in the first threat stage 2 has one demand and one random supply of A is dropped. We have l_2(y) = 1/25 and l_2′(y) = 1/5, so a·l_2′(y) = 3/25 < 1 and s(1−a) = 4/125 ≤ a. Therefore

- Y_0 = [24/25 − (3/5)(1 − 1/25 + 2/25)]/(1 − 3/25) = (42/125)/(22/25) = 21/55,
- U_0 = (3/5)(42/25) − 17/25 − (2/5)(21/55) = 241/1375,
- a·Y_0 + s·U_0 = 8357/34375, and 1+a+s = 42/25.

So

C ≤ 1 − 8357/57750 = 49393/57750 = 0.855290….

**A value close to U_3(3/5).** Take y_0 = 771/2000 in Lemma 5. Then d = 771/4000, α = 3432000/9237559 and α(1 + y_0/2) < 1, and n = 4000 gives integer sizes. So Theorem A alone gives

C ≤ 7914523/9237559 = 0.856776….

## 11. Numerical checks

The script [code/verify.py](code/verify.py) tests the following; its output is in [code/verify.log](code/verify.log). The proofs above do not depend on it.

- The values of V_k(R), U_k(R), C_k(R) and C_2(R) for k = 3, 4, 5, 10 and online.
- D_{k−1} > 0 on [0,R_k], α(1 + l′) < 1 at the maximizer, and C_k(R) ≤ U_k(R), on a grid of 400 values of R for ten values of k; on the same grid U_k(R) < C_2(R) for k ≥ 3 and R ≥ 0.05, and U_2(R) = C_2(R) up to rounding.
- For k = 3 to 12 and online, on a grid of 100 values of R: α·y* > l at the maximizer of h, C_k(R) ≤ V_k(R), a·l′ < 1 and s*(y)(1−a) < a on a grid of y, and V_k(R) < U_k(R) for R ≥ 0.1. For smaller R the difference is close to the accuracy of floating-point numbers.
- V_k(R_k) > R_k for k = 3 to 59, and U_2(R_2) = R_2.
- Lemma 3 in exact rational arithmetic for m = 1 to 8, and the recursion for l_m on a grid.
- The three bounds of Section 10 in exact rational arithmetic, and Lemma 7 at rational points close to the maximizer for k = 3, 4, 5 and R = 0.5, 0.55, 0.6, 0.62.
- Linear programs for explicit instances with R = 3/5, with one variable for each edge and state of information, one robustness constraint for every possible sequence of dropped sets, and no symmetry assumption. For the instances with ten and fifteen supplies in Section 10 the optimal values are exactly 6/7 and 49393/57750, confirmed by exact primal and dual solutions. For five other instances, one of them with k = 4, the value agrees with the formula to 7 digits.
- The linear program of [1027], evaluated for the comparison in the [README](README.md). At n = 200 it gives 0.8467 for R = 0.6075, where V_∞ is 0.8421, then 0.8404 for R = 0.61, where V_∞ is 0.8401, and 0.8338 for R = 0.6125, where V_∞ is 0.8380. In these computations the value of the program decreases with n, and Table 1 of [1027] (n = 1000) has 0.862 at R = 0.600 and 0.788 at R = 0.625. From these values the crossing is estimated at R of about 0.609.
