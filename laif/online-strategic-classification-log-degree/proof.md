# Proofs: online strategic classification with randomized learners

## 1. Setting and results

**Model [995].** G is an undirected graph on a vertex set X with maximum degree Δ, and N[x] is the closed neighbourhood of x. A classifier is a map f: X → {−1, +1}. In round t = 1, …, T the learner chooses a distribution D_t over classifiers, the adversary sees D_t and chooses an agent (x_t, y_t), and f_t is drawn from D_t. The agent stays at x_t if f_t(x_t) = +1 or if f_t is negative on all of N[x_t]; otherwise it moves to a vertex of N[x_t] that is positive under f_t, by a fixed tie-breaking rule. The learner sees the final position z_t and y_t, and makes a mistake if f_t(z_t) ≠ y_t. So

- f errs on (x, +1) exactly if f is negative on all of N[x];
- f errs on (x, −1) exactly if f is positive somewhere on N[x].

The sequence is realizable: some h* ∈ H errs on no agent. M is the number of mistakes, d ≥ 1 is the Littlestone dimension of H, n = |H| if H is finite, and ln is the natural logarithm. The all-positive classifier is h⁺. The number 2.718… is written exp(1). Asymptotic constants are absolute unless stated otherwise.

**Directed graphs.** Theorem 1 also holds for directed graphs, with N[x] = {x} ∪ {x′: there is an arc from x to x′} and Δ the maximum out-degree: its proof uses only the two rules above, |N[x]| ≤ Δ+1, and that an agent stays if f(x) = +1 or if the prediction is negative. The graphs in the lower bounds are undirected.

**Theorem 1 (upper bound).** Let Δ ≥ 2, T ≥ 24 d ln Δ and ℓ = min{ln Δ, ln(T/(d ln Δ))}. There is a learner with E[M] ≤ 121 √(T d ln Δ/ℓ) on every realizable sequence. If n = |H| ≥ 2 is finite and T ≥ 24 ln n, there is a learner with E[M] ≤ 41 √(T ln n/ln(T/ln n)).

**Theorem 2 (lower bound, finite classes).** Let 10⁶ ln n ≤ T ≤ √n. There are a graph, a class of size n and Littlestone dimension 1, and a realizable adversary such that every learner has E[M] ≥ 0.001 √(T ln n/ln(T/ln n)).

**Theorem 3 (lower bound with d and Δ).** Let 2·10⁶ d ln Δ ≤ T ≤ dΔ^(1/4). There are a graph of maximum degree Δ, a class of Littlestone dimension d and a realizable adversary such that every learner has E[M] ≥ (1/2900) √(T d ln Δ/ln(T/(d ln Δ))). The range is empty unless Δ is about 5·10³² or more.

**Proposition 4 (lower bound for small T).** Let T ≥ 1.

1. For all d ≥ 1 and Δ ≥ 2 there are a graph of maximum degree Δ, a class of Littlestone dimension d and a realizable adversary such that every learner has E[M] ≥ min{T, d⌊log₂ Δ⌋}/2.
2. For all n ≥ 2 there are a graph, a class of size n and a realizable adversary such that every learner has E[M] ≥ min{T, ⌊log₂ n⌋}/2.

**Corollary 5.** Let C = 2·10⁶.

1. For C d ln Δ ≤ T ≤ dΔ² the optimal expected number of mistakes, in the worst case over graphs of maximum degree Δ and classes of Littlestone dimension d, is Θ(√(T d ln Δ/ℓ)).
2. For fixed c ∈ (0,2) and dΔ^c ≤ T ≤ dΔ² it is Θ(√(Td)), with constants that depend on c.
3. For n ≥ 2 and T ≥ C ln n, the optimal expected number of mistakes in the worst case over graphs and classes of size n is Θ(min{√(T ln n/ln(1+T/ln n)), n}).
4. For T > dΔ² there is a learner with E[M] = O(min{√(Td), dΔ ln Δ}).
5. For 1 ≤ T ≤ C d ln Δ the optimal expected number of mistakes in part 1 is Θ(T), and for 1 ≤ T ≤ C ln n the one in part 3 is Θ(T). So the rate with d and Δ is determined up to constants for all T ≤ dΔ².

**What is known.** Theorem 3 of [995] is O(min{√(T ln n), n}), Theorem 4 of [995] is O(√(T d ln Δ)), Corollary 5 of [995] adds the bound O(dΔ ln Δ), which uses a deterministic learner of [997], Theorem 6 of [995] is Ω(min{n, √T}), and Corollary 7 of [995] is Ω(min{√(Td), dΔ}). The formula in part 3 is the rate of apple tasting, Theorem 14 and Corollary 16 of [998]. Theorem 21 of [997] gives a lower bound of d log Δ mistakes in the fully informative setting, where the learner sees x_t before it chooses f_t; it is stated for any algorithm, proved for deterministic learners and extended to randomized ones by a known technique. It carries over directly to the present model, because the learner in that setting sees more. So the bound Ω(min{T, d ln Δ}) is known here, and with the trivial bound T also the rate Θ(T) in part 5 for d and Δ. Proposition 4 only adds a short direct proof with an explicit constant on the same instance; its part 2 is a standard argument. Theorems 1 to 3 for the strategic model are new, to our knowledge.

## 2. Upper bound

**Experts.** As in Algorithm 4 of [995], an expert E is a copy of the standard optimal algorithm of [999] that has been fed a finite sequence of labelled vertices. It outputs a classifier h_E, and E(x, y) is the expert obtained by feeding (x, y) to E. If no hypothesis in H agrees with the sequence of an expert, the expert outputs the all-negative classifier from then on. At the start there is one expert with the empty sequence and weight 1. Let W be the total weight. Put λ = 1/Δ ≤ 1/2.

**Play.** In each round, with probability q ∈ (0, 1/4] play h⁺. Otherwise draw two experts E, E′ independently with probabilities proportional to their weights, and play f = max(h_E, h_E′), which is positive where at least one of the two is positive.

**Update.** If h⁺ was played or the prediction was negative, then the agent did not move, so z_t = x_t is known. In this case, and only then, replace every expert E of weight w for which h_E errs on (x_t, y_t):

- if y_t = −1, by E(x, −1) with weight λw, where x ∈ N[x_t] is a vertex with h_E(x) = +1;
- if y_t = +1, by the experts E(x, +1), x ∈ N[x_t], each with weight λw/|N[x_t]|.

**Finite classes.** The experts are the hypotheses that are consistent with all agents whose position was known, with equal weights. A wrong hypothesis is removed, that is λ = 0.

**Lemma 1 (one round).** Fix the past and the agent (x, y). Let ω be the fraction of the weight that belongs to experts that err on (x, y), and β = 1 − ω. Then

- the probability that f errs, given that h⁺ is not played, is ω² if y = +1 and 1 − β² if y = −1;
- the probability of an update is at least q + (1−q)ω² if y = +1 and at least q + (1−q)β² if y = −1, with equality unless max(h_E, h_E′) can be equal to h⁺;
- an update changes the total weight from W to W′ = W(β + λω).

*Proof.* Let y = +1. Then f errs exactly if f is negative on N[x], that is if both experts are negative on N[x], that is if both err. These are also the cases in which f predicts negative. Let y = −1. Then f errs exactly if f is positive somewhere on N[x], that is if at least one expert errs, and f predicts negative exactly if neither errs. An update happens if h⁺ is chosen with probability q or if the prediction is negative; if a pair of experts happens to give f = h⁺, there is an update as well, which only increases the probability. The last claim holds since a wrong expert of weight w is replaced by experts of total weight λw. ∎

**Lemma 2 (error against progress).** Let L = min{ln(1/q), ln Δ}, or L = ln(1/q) for finite classes. In the situation of Lemma 1, let W⁺ be the total weight after the round. If ω < 1 or λ > 0, then

Pr[f errs and h⁺ is not played] ≤ (20/(qL)) · E[ln(W/W⁺)].

*Proof.* Put g = −ln(β + λω) and let G = E[ln(W/W⁺)], which is g times the probability of an update. If ω = 0 both sides are 0, so let ω > 0. Since λ ≤ 1/2, we have g = −ln(1 − (1−λ)ω) ≥ ω/2. We use 1 − q ≥ 3/4 and two facts for q ∈ (0, 1/4]: √q ln(1/q) ≤ 2/exp(1) < 0.74, and q ln(1/q) ≤ (ln 4)/4 < 0.35. Also L ≤ ln(1/q).

*Case y = +1.* The error is at most ω² and G ≥ (q + 3ω²/4) ω/2. By the inequality between arithmetic and geometric means, q + 3ω²/4 ≥ √(3q) ω. So the ratio of error and G is at most 2/√(3q) ≤ 1.16/√q ≤ 1.16 · 0.74/(q ln(1/q)) ≤ 1/(qL).

*Case y = −1, ω ≤ 1/2.* The error is at most 1 − β² = ω(1+β) ≤ 2ω. Since β ≥ 1/2, G ≥ (3/4)(1/4)(ω/2) = 3ω/32. The ratio is at most 64/3, and (64/3) qL ≤ (64/3) · 0.35 < 8.

*Case y = −1, ω > 1/2.* The error is at most 1. Here β + λω ≤ (1+β)/2 ≤ 3/4, so g ≥ ln(4/3) > 0.28. Moreover G ≥ (q + 3β²/4) g.

- If β ≥ q^(1/4), then G ≥ (3/4) √q · 0.28 = 0.21 √q. So 1/G ≤ 4.8/√q ≤ 4.8 · 0.74/(q ln(1/q)) ≤ 4/(qL).
- If β < q^(1/4), then G ≥ qg, and it is enough that g ≥ L/20. We have β + λω ≤ q^(1/4) + λ ≤ exp(−L/4) + exp(−L) ≤ 2 exp(−L/4), so g ≥ L/4 − ln 2. (For finite classes λ = 0 and g ≥ L/4.) If L ≥ 8 ln 2, this gives g ≥ L/8. If L < 8 ln 2, then g ≥ 0.28 > 0.05 · 8 ln 2 > L/20. ∎

**Lemma 3 (budget).** On a realizable sequence the total weight is always at least Δ^(−3d). For finite classes, the number of remaining hypotheses is always at least 1.

*Proof.* The replacement rule is the one of [995] with different weights, so Lemma 11 of [995] applies: at any time there is an expert whose sequence is realizable by h* and forces a mistake of the algorithm of [999] at every element. To recall the reason: if this expert errs on (x_t, +1), it is negative on N[x_t], while h* is positive at some x ∈ N[x_t], and E(x, +1) continues the sequence; if it errs on (x_t, −1), then h* is negative on N[x_t], and E(x, −1) continues the sequence, where x was positive under h_E. The algorithm of [999] makes at most d mistakes on a realizable sequence, so the sequence has length at most d. Each step multiplies the weight by at least λ/(Δ+1), and Δ(Δ+1) ≤ Δ³ for Δ ≥ 2. For finite classes h* is never removed. ∎

**Proof of Theorem 1.** Lemma 2 holds conditionally on the past, for every choice of the agent that depends on the past and on D_t. Sum it over the rounds. The rounds with h⁺ contribute at most qT mistakes in expectation, and the logarithm of the weight drops in total by at most 3d ln Δ by Lemma 3, or by ln n for finite classes. So

E[M] ≤ qT + 60 d ln Δ/(qL), and E[M] ≤ qT + 20 ln n/(qL) for finite classes.

Let A = d ln Δ and q = √(A/(Tℓ)). We claim q ≤ 1/4 and L ≥ ℓ/2. For the first, Tℓ/A ≥ 16 is needed. As T/A ≥ 24, this holds if ℓ = ln(T/A) ≥ ln 24 > 3, and also if ℓ = ln Δ ≥ ln 2, since 24 ln 2 > 16. For the second, ln Δ ≥ ℓ, and ln(1/q) = (ln(T/A) + ln ℓ)/2. If ℓ ≥ 1 this is at least ℓ/2. If ℓ < 1, then ln(1/q) ≥ ln 4 > ℓ/2. Hence

E[M] ≤ qT + 120 A/(qℓ) = 121 √(TA/ℓ).

For finite classes put A = ln n, ℓ = ln(T/A) ≥ ln 24 and the same q. Then q ≤ 1/4 and L = ln(1/q) ≥ ℓ/2 as before, so E[M] ≤ qT + 40 A/(qℓ) = 41 √(TA/ℓ). ∎

## 3. Lower bound for finite classes

**Graph.** Let r ≥ 7 be a prime, k ≥ 2, F_r the field with r elements, and P = F_r^k with N = r^k points. The pool S consists of all pairs s = (u, w) ∈ F_r^k × F_r, so |S| = rN. Let H_s = {p ∈ P: u·p + w = 0}. For u ≠ 0 this is a hyperplane. For u = 0 it is P if w = 0 and empty otherwise; these r elements stay in the pool, and all statements below include them. The vertices are the points of P, a vertex v_s for each s ∈ S, and three vertices L, R, z. The edges are:

- v_s is adjacent to all points in P \ H_s and to L;
- R is adjacent to all points of P and to z.

The hypotheses are the singletons h_j, j ∈ P: h_j is positive at j and negative elsewhere. Ties are broken towards the smallest point of P in a fixed order, and by any fixed rule if no point of P is a candidate. This is the construction of Section 3.1.2 of [995], with the sets H_s in place of single points. The degree of L is rN, and all other degrees are at most rN: for v_s and R they are at most N+1, for z it is 1, and for a point p it is rN − N + 1. The class of singletons has Littlestone dimension 1.

**Independence.** For each p ∈ P and each u there is exactly one w with p ∈ H_(u,w). So exactly N elements s ∈ S satisfy p ∈ H_s. Let a ≠ j be points. If s is uniform among the elements with j ∈ H_s, then u is uniform in F_r^k, and a ∈ H_s exactly if u·(a−j) = 0, which holds for r^(k−1) of the r^k vectors u, including u = 0. So

Pr[a ∈ H_s | j ∈ H_s] = 1/r. (1)

If s is uniform in S, then Pr[a ∈ H_s] = 1/r for every a.

**Adversary.** Define three sets of classifiers, as in [995]: 𝒜 contains f if f is positive at L or at some v_s; ℬ contains f if f is positive at R or z; 𝒞 contains f if f is negative on P, R and z. The adversary draws j ∈ P uniformly at the start. In each round:

1. if D_t(𝒜) ≥ 1/r, it plays (L, −1); else if D_t(ℬ) ≥ 1/r, it plays (z, −1); else if D_t(𝒞) ≥ 1/r, it plays (R, +1). These are *punishing rounds*;
2. otherwise it draws s uniformly from the elements with j ∈ H_s, independently of the past, and plays (v_s, −1). These are *hyperplane rounds*.

All agents are consistent with h_j: the point j is not in N[L] or N[z], it is in N[R], and it is not in N[v_s] if j ∈ H_s.

**Punishing rounds.** Each f ∈ 𝒜 errs on (L, −1), each f ∈ ℬ errs on (z, −1), and each f ∈ 𝒞 errs on (R, +1). So the error probability is at least 1/r. The agent is a function of D_t, so the learner gets no information on j.

**Hyperplane rounds.** Call f *good* if it is in none of 𝒜, ℬ, 𝒞. In a hyperplane round f_t is good with probability at least 1 − 3/r. A good f is negative at L, R, z and all v_s, and positive somewhere on P. Let a = a(f) be the smallest point of P that is positive under f. If f_t is good and a = j, we call the round a *hit*.

We give the learner more information than it has in the model. After a hyperplane round it receives s if f_t is not good or if a(f_t) ∈ H_s; we call this a *reveal*. Otherwise it is told only that there is no reveal. This determines the feedback of the model: with s known, z_t can be computed; with no reveal, a ∉ H_s is a neighbour of v_s, and it is the smallest positive one, so z_t = a. In the latter case the learner makes a mistake.

**Lemma 4 (likelihood ratio).** Let Q be the process in which s is drawn uniformly from S in every hyperplane round, independently of j, and all else is the same. For each j, the probability of any transcript of the learner under the real process with hidden point j is at most r^ρ times its probability under Q, where ρ is the number of reveals in the transcript.

*Proof.* The transcript contains the randomness of the learner, the classifiers f_t and the signals. Given the past, D_t and the type of the round are determined, and f_t has the same law in both processes and is independent of s. Compare the signals in a hyperplane round. A reveal of a given s has probability 0 or 1/N in the real process and 1/(rN) under Q, so the ratio is at most r. The event of no reveal, for good f_t with a = a(f_t), has probability 1 − 1/r under Q. In the real process it has probability 1 − 1/r if a ≠ j, by (1), and 0 if a = j. So the ratio is at most 1. ∎

**Lemma 5 (hits are rare).** Let K = ⌊rk/160⌋. The probability of a hit within the first K hyperplane rounds is at most 0.11.

*Proof.* Let B = k/4, so r^B = N^(1/4). In a hyperplane round the probability of a reveal without a hit is at most 3/r + 1/r = 4/r, by (1). So the expected number of such reveals in the first K hyperplane rounds is at most 4K/r ≤ k/40 = B/10. By Markov's inequality it exceeds B with probability at most 1/10.

If it does not exceed B and there is a hit, then at the first hit there were at most B reveals before. Consider the event that the i-th hyperplane round is a hit and that at most B reveals occurred before it. It is determined by j, the transcript before this round and f_t. Under Q these data are independent of j, and j is uniform in P, so the probability under Q is at most 1/N. By Lemma 4 the real probability is at most N^(1/4)/N. The sum over i ≤ K is at most

K N^(−3/4) ≤ (k/160) r^(1−3k/4) ≤ 0.01,

since k ≥ 2 and r ≥ 7; the middle expression decreases in k and in r. ∎

**Lemma 6.** If T ≥ 2K, then every learner has E[M] ≥ 0.8 · min{T/(2r), 0.48 K} − 1.

*Proof.* Let m be the number of hyperplane rounds among the T rounds, and let κ be the number of hyperplane rounds with index at most K, up to and including the first hit. In a hyperplane round the learner errs if f_t is good, a ≠ j and a ∉ H_s. Given the past, this has probability at least (1 − 1/r)(1 − 3/r − η_t), where η_t is the probability of a hit in this round. The sum of the η_t over the κ rounds has expectation equal to the probability of a hit among them, at most 1. As r ≥ 7, (1 − 1/r)(1 − 3/r) ≥ 24/49 > 0.48. So

E[M] ≥ E[(T − m)/r + 0.48 κ] − 1.

With probability at least 0.89 there is no hit in the first K hyperplane rounds. Then either m ≥ K and κ = K, or m < K and T − m ≥ T − K ≥ T/2. ∎

**Proof of Theorem 2.** Let x = T/ln n ≥ 10⁶. Let r be a prime with √(x ln x) ≤ r ≤ 2√(x ln x), which exists by Bertrand's postulate, and k = ⌊ln n/ln r⌋. Then r ≥ 7 and N = r^k ≤ n. We check the conditions.

- As T ≤ √n, ln x ≤ (ln n)/2, so r² ≤ 4x ln x ≤ 2T ≤ 2√n ≤ n. Hence k ≥ 2, and k ≥ (2/3) ln n/ln r.
- As 4 ln x ≤ x, r ≤ 2√(x ln x) ≤ x, so ln r ≤ ln x.
- As ln r ≥ 1, K ≤ r ln n/160 ≤ 2√(x ln x) ln n/160 ≤ x ln n/160 ≤ T/2.

Let Σ = √(T ln n/ln x) = ln n · √(x/ln x). Then T/(2r) ≥ T/(4√(x ln x)) = Σ/4, and

rk/160 ≥ (1/240) √(x ln x) · ln n/ln x = Σ/240.

By Lemma 6, E[M] ≥ 0.8 · 0.48 · (Σ/240 − 1) − 1 ≥ 0.0016 Σ − 1.4. Since √n ≥ T ≥ 10⁶ ln n we have ln n ≥ 27, and √(x/ln x) ≥ 260, so Σ ≥ 7000 and 1.4 ≤ 0.0002 Σ. So E[M] ≥ 0.001 Σ.

To obtain a class of size exactly n, add n − N isolated vertices and their singletons. The hidden point is still uniform in P, and the learner may be told this. The Littlestone dimension stays 1. ∎

## 4. Lower bound with d and Δ

**Proof of Theorem 3.** The range is nonempty only if Δ^(1/4) ≥ 2·10⁶ ln Δ, that is, only if Δ is about 5·10³² or more. Let T′ = ⌊T/d⌋ ≥ T/(2d) and n = ⌊Δ^(3/4)⌋. Then T′ ≥ 10⁶ ln Δ ≥ 10⁶ ln n and T′ ≤ Δ^(1/4) ≤ √n, so the proof of Theorem 2 applies to T′ and n. As shown there, r² ≤ 2T′ ≤ 2Δ^(1/4), so r ≤ Δ^(1/4), and the graph has maximum degree rN ≤ rn ≤ Δ.

Take d disjoint copies of this graph, each with its own set P. The class consists of all classifiers that are positive at exactly one point of P in each copy and negative elsewhere. Its Littlestone dimension is d: mistake trees of the copies can be concatenated, which gives at least d, and the learner that treats each copy separately makes at most one mistake per copy, which gives at most d. To obtain maximum degree exactly Δ, add a disjoint star with Δ leaves on which all hypotheses are negative.

The adversary draws the hidden points of the copies independently and plays T′ rounds in each copy, one copy after another. In the remaining T − dT′ < d rounds it plays (b, −1) for a fixed leaf b of the star. Every hypothesis is negative on N[b], so these agents are consistent with the hidden hypothesis and the whole sequence of T agents is realizable. The learner may or may not err in these rounds; mistakes there only add to M, and the lower bound does not count them. In copy i the past in the other copies is independent of the hidden point of copy i, so it acts as private randomness of the learner, and only the restriction of f_t to copy i matters. Theorem 2 gives at least 0.001 √(T′ ln n/ln(T′/ln n)) expected mistakes per copy. Let y = T/(d ln Δ). We have ln n ≥ (ln Δ)/2, so T′/ln n ≤ 2y and ln(2y) ≤ 2 ln y. Hence

E[M] ≥ (d/1000) · √( (T/(2d)) · (ln Δ)/2 / (2 ln y) ) = (1/1000) √(T d ln Δ/(8 ln y)) ≥ (1/2900) √(T d ln Δ/ln y). ∎

## 5. Lower bound for small T

**Proof of Proposition 4.** *Part 1.* Let m = ⌊log₂ Δ⌋ ≥ 1 and k = 2^m ≤ Δ. First let d = 1. Take m disjoint stars with centres c_1, …, c_m, where c_i is adjacent to leaves x_(i,0), …, x_(i,k−1). For 0 ≤ j < k let b_i(j) be the i-th binary digit of j. The hypothesis h_j is positive at x_(i,j) for each i with b_i(j) = 1, and negative elsewhere. This is the instance of Theorem 21 of [997].

The Littlestone dimension is 1. It is at least 1, since h_0 ≠ h_1. It is at most 1, since the learner that predicts −1 until it sees a positive vertex x_(i,j) knows j after its first mistake.

For general d take d disjoint copies, and let the class consist of all combinations of one hypothesis per copy. As in the proof of Theorem 3, its Littlestone dimension is d. A disjoint star with Δ leaves, on which all hypotheses are negative, makes the maximum degree Δ.

The adversary draws the hidden indices of the copies independently and uniformly from {0, …, k−1}. The dm centres get labels: the centre c_i in a copy with hidden index j has the label +1 if b_i(j) = 1 and −1 otherwise. In the first min{T, dm} rounds the adversary plays the different centres with their labels, in a fixed order; in the remaining rounds it repeats the first agent. These agents are consistent with the hidden hypothesis h*: if b_i(j) = 1, then h* is positive at the neighbour x_(i,j) of c_i, and if b_i(j) = 0, then h* is negative at c_i and at all its neighbours.

The digits of a uniform index are independent fair bits, so the dm labels are independent fair bits. In round t ≤ min{T, dm} the feedback of the earlier rounds is a function of the earlier classifiers, agents and labels, and the agents are known in advance. So f_t is independent of y_t. The prediction for the agent x_t is determined by f_t: it is +1 if f_t is positive somewhere on N[x_t] and −1 otherwise. So it differs from y_t with probability exactly 1/2. Sum over the rounds.

*Part 2.* Let m = ⌊log₂ n⌋. Take m isolated vertices and all 2^m classifiers on them, extended by −1 to n − 2^m further isolated vertices, and add for each further vertex the classifier that is positive only there. This class has n elements. The adversary draws one of the first 2^m classifiers uniformly and plays the m vertices with its labels, then repeats the first agent. The labels are independent fair bits, and the claim follows as in part 1. ∎

## 6. The rates

**Proof of Corollary 5.** *Part 1.* The upper bound is Theorem 1. For T ≤ dΔ^(1/4) the lower bound is Theorem 3, since T/(d ln Δ) ≤ Δ^(1/4)/ln Δ < Δ and so ℓ = ln(T/(d ln Δ)). For dΔ^(1/4) ≤ T ≤ dΔ², Corollary 7 of [995] gives Ω(√(Td)), as √(Td) ≤ dΔ. It remains to see that ℓ ≥ (ln Δ)/16 here. As ln Δ ≤ (8/exp(1)) Δ^(1/8), we have ln(T/(d ln Δ)) ≥ (ln Δ)/8 − ln(8/exp(1)) ≥ (ln Δ)/8 − 1.08. If ln Δ ≥ 18, this is at least (ln Δ)/16. If ln Δ < 18, then ln(T/(d ln Δ)) ≥ ln C > 14 > (ln Δ)/16.

*Part 2.* The lower bound is Corollary 7 of [995]. For the upper bound let first T ≥ 24 d ln Δ. As ln Δ ≤ (2/(c · exp(1))) Δ^(c/2), we have ln(T/(d ln Δ)) ≥ (c/2) ln Δ − ln(2/(c · exp(1))). For Δ above a constant that depends on c this is at least (c/4) ln Δ. For smaller Δ it is at least ln 24 while ln Δ is bounded in terms of c. So ℓ is at least a constant, depending on c, times ln Δ, and Theorem 1 gives O(√(Td)). If T < 24 d ln Δ, then Δ^c ≤ T/d < 24 ln Δ, so Δ is bounded in terms of c, and Theorem 4 of [995] gives O(√(Td)).

*Part 3.* Let Φ = √(T ln n/ln(1+T/ln n)). For T ≥ C ln n, ln(1+T/ln n) ≤ 2 ln(T/ln n), so Theorem 1 gives O(Φ), and Theorem 3 of [995] gives O(n). For T ≤ √n, Theorem 2 gives Ω(Φ). For T ≥ √n, Theorem 6 of [995] gives Ω(min{√T, n}), and we need Φ = O(√T), that is ln(1+T/ln n) = Ω(ln n). This holds since T/ln n ≥ √n/ln n for large n, and for bounded n since T/ln n ≥ C.

*Part 4.* The bound O(dΔ ln Δ) is Corollary 5 of [995]. If T ≥ 24 d ln Δ, then T/(d ln Δ) > Δ²/ln Δ ≥ Δ, so ℓ = ln Δ and Theorem 1 gives 121 √(Td). If T < 24 d ln Δ, then Δ² < 24 ln Δ, so Δ is bounded, and Theorem 4 of [995] gives O(√(Td)).

*Part 5.* Always E[M] ≤ T. As ⌊a⌋ ≥ a/2 for a ≥ 1 and log₂ Δ ≥ ln Δ ≥ T/(Cd), Proposition 4 gives E[M] ≥ min{T, d log₂ Δ}/4 ≥ T/(4C). In the same way, log₂ n ≥ ln n ≥ T/C gives E[M] ≥ T/(4C) for finite classes. The last statement combines this with part 1. ∎
