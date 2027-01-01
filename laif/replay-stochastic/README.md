# Learning from replayed labels with random points: the worst-case rate is √(dT)

Posted 2026-12-25.

A learner receives labels that may come from its own earlier hypotheses. This is a basic model of a system that is trained on its own outputs. The points are drawn i.i.d., and nature decides in each round which label to show.

## Results

Here d ≥ 1 is the VC dimension, T the number of rounds (T ≥ d in Theorems 1 and 2), and ThD(H) the threshold dimension of [1].

| Result | Statement | Status |
|---|---|---|
| Theorem 1 (upper bound) | For every intersection-closed class, the closure algorithm makes at most min{ThD(H), e√(dT) + 1} mistakes in expectation, even if nature sees all points in advance | The bound e√(dT) + 1: proved in Lean. The bound ThD(H): Proof.paper |
| Theorem 2 (lower bound) | For every d there is an intersection-closed class of VC dimension d on which every learner, proper or not, randomized or not, makes at least √(dT)/1280 mistakes in expectation | Proof.paper |
| Theorem 3 (lower bound for each class) | For every class H with ThD(H) ≥ 1, every learner makes at least min{ThD(H), √T}/1280 mistakes in expectation, for some distribution and some target in H | Proof.paper |

Theorems 1 and 2 give the worst-case rate Θ(√(dT)) over intersection-closed classes of VC dimension d. The class in Theorem 2 does not depend on T. In Theorems 2 and 3 the distribution and the target are fixed before the game; they may depend on the learner's strategy and on T, but not on the learner's coins.

## Model

This is the replay setting of arXiv v1 of [1] (Definitions 2 and 3 there), read so that nature may choose between the true label and a replay after seeing the point. The definitions do not spell out this order; the proof of Lemma 4 there uses it for i.i.d. points. X is a domain, H a class of subsets of X, D a distribution on X. In round t = 1, …, T:

1. the learner outputs a hypothesis h_t ⊆ X,
2. a point x_t is drawn from D, independently of the past,
3. nature shows a label y_t that is either f\*(x_t) for the target f\* ∈ H, or h_i(x_t) for some i < t. It may use x_t and the whole history.

Round t is a mistake if y_t = f\*(x_t) and y_t ≠ h_t(x_t). The learner is not told which labels are replayed.

H is intersection-closed if it is closed under arbitrary intersections. For S contained in some member of H, clos(S) is the smallest member that contains S. The closure algorithm starts with the smallest member of H and replaces h by clos(h ∪ {x}) when it sees label 1 on a point x with h(x) = 0. For uncountable X we assume, as is usual, that the events "x_j lies outside clos(S)" and "S lies in a member of H", for finite sets S of sample points, are measurable. Without this the statement can fail: under the continuum hypothesis, take the initial segments of a well-order of [0,1] of type ω₁, the uniform distribution and the target [0,1], where every round with a true label is a mistake with probability 1.

## Relation to [1]

For intersection-closed classes and i.i.d. points, [1] states the upper bound O(min{ThD(H), d log T}) and, for deterministic learners, a lower bound Ω(min{ExThD(H), log T}), where ExThD(H) is of the order of ThD(H) for these classes, and asks for the gap to be closed. The analysis of the d log T term considers the nature that always shows the true label. In the model as stated above, nature may also replay a label after seeing x_t. It can then hide the large updates and show only the small ones, which gives the larger rate √(dT). This hints at a possible gap between the stated model and the assumption behind the d log T bound. The comparison refers to arXiv v1 of [1] only, under the reading given in the model section.

The d log T bound does hold in two natural variants:

- **Always the true label.** By step 1 below, round t is a mistake with probability at most min{1, d/t}, so the closure algorithm makes at most d(1 + ln(T/d)) mistakes in expectation.
- **The source is chosen before the point, and the target is fixed.** If nature decides between "truth" and an index i before x_t is drawn, the points of the truth rounds are again i.i.d., and the same bound holds.

So the order in which nature sees the point and picks the source of the label separates log T from √T. The ThD(H) term and all results of [1] for adaptively chosen points are not affected.

## Proof of Theorem 1

Call a sequence z_1, …, z_k *free* if all its points lie in one member of H and z_j ∉ clos({z_1, …, z_{j−1}}) for every j, where clos(∅) is the smallest member of H.

The closure algorithm always has h_t ⊆ f\*, and its hypotheses only grow. If it sees label 1 on a point with h_t(x_t) = 0, no earlier hypothesis has label 1 there, so the label is the truth. Hence the mistakes are exactly the updates, and the points of the mistakes form a free subsequence of x_1, …, x_T. Let L be the length of the longest free subsequence. It does not depend on nature, and M_T ≤ L.

The bound L ≤ ThD(H), which is also in [1], follows since the sets clos({z_1, …, z_j}), 0 ≤ j ≤ k, cut out all k + 1 thresholds on a free sequence z_1, …, z_k.

**Step 1.** Let S be a finite multiset of points in one member of H, and call z ∈ S *extreme* if z ∉ clos(S \ {z}), where one copy of z is removed. A repeated point is not extreme. The set E of extreme points is shattered by H: for B ⊆ E, the set clos(S \ (E \ B)) contains B, and it contains no e ∈ E \ B, because it is a subset of clos(S \ {e}). So |E| ≤ d.

**Step 2.** For a multiset S of k points let p(S) be the fraction of its orders that are free sequences. If an order is free, its last point is extreme in S and the order of the others is free. So p(S) is at most 1/k times the sum of p(S \ {e}) over the at most d extreme points e, and by induction p(S) ≤ ∏_{j≤k} min{1, d/j} ≤ d^k/k!. For k i.i.d. points all orders of the drawn multiset are equally likely, so they form a free sequence with probability at most d^k/k!.

**Step 3.** By a union bound over the subsequences of length k,

Pr[L ≥ k] ≤ C(T,k) · d^k/k! ≤ (eT/k)^k (ed/k)^k = (e√(dT)/k)^{2k}.

Let a = e√(dT). For k ≥ a we use a/k ≤ e^{a/k − 1}, so the probability is at most e^{−2(k−a)}. With ⌈a⌉ = a + s, 0 ≤ s < 1, summing over k ≥ 1 gives E[L] ≤ a + s − 1 + e^{−2s}/(1 − e^{−2}). This is convex in s and equals a + 1/(e² − 1) for s = 0 and s = 1. So E[L] ≤ e√(dT) + 1. ∎

In this generality the constant e cannot be replaced by a constant below 2: for d copies of [0,1] with initial segments and uniform points, a free subsequence is an increasing subsequence in each copy, and a nature that knows all points forces (2 − o(1))√(dT) mistakes as d → ∞ and T/d → ∞.

## Proof of Theorems 2 and 3

**The chain game.** In this part d is the number of chains. Take d chains with n ≥ 4 points 1, …, n each. Assume that the class, restricted to these dn points, contains every product of thresholds {1, …, k}, one threshold for each chain. Let T ≥ dn². The distribution D picks a chain uniformly, and in the chain the points 1 and n (the *anchors*) with probability 1/4 each, and each of the n − 2 inner points with probability 1/(2(n−2)).

**Claim.** Every learner makes at least dn/1024 mistakes in expectation for some fixed target.

*Targets.* Draw the target of each chain independently. A fair coin picks the direction, up or down. Down is up after reversing the chain and swapping the labels, so we describe up. With probability 1/2 the threshold is k = n − 1 (the *top* target). Otherwise an inner point p is drawn uniformly, and k is p or p − 1 with probability 1/2 each. Always 1 ≤ k ≤ n − 1, so the anchors have the true labels 1 and 0 for every target.

*Nature.* In round 1 it shows the truth. From round 2 on, it plays as follows in each chain. Let Z be the set of inner points on which h_1 is 0. Anchors get the truth, and inner points outside Z get the label h_1 = 1. A pointer starts at the smallest point of Z. Points of Z below the pointer get the truth, which is 1, and points above it get h_1 = 0. When the pointer itself is drawn:

- if it is not p, nature shows the truth, and if the truth is 1 the pointer moves to the next point of Z;
- if it is p and the learner predicts 0, the same rule applies;
- if it is p and the learner predicts 1, nature shows h_1(p) = 0. The pointer stays, and from now on nature shows on p the label that the learner does not predict.

After that last case both labels on p are available as replays, so all labels are legal.

*Analysis.* Fix a chain, the targets of the other chains and the coins of the learner. With probability at least 1/2 the direction is such that |Z| ≥ (n−2)/2, and with probability 1/2 the first point is an anchor (of any chain). Assume both. Consider the game with the top target up to round ⌈T/2⌉. In each round from 2 on, the pointer is drawn with probability q = 1/(2d(n−2)) until Z is used up. As T ≥ dn², the expected number of draws in these rounds, without the cap |Z|, is at least n/4. As |Z| ≥ n/4 as well, and the median of a binomial variable is at least its mean rounded down, the expected number of pointer draws is at least ⌊n/4⌋/2 ≥ n/16. Let N₀ and N₁ count the pointer draws on which the learner predicts 0 and 1. So E[N₀ + N₁] ≥ n/16.

With the top target, each draw counted in N₀ is a mistake. This gives E[N₀] mistakes.

Now let s_p be the probability that p is a pointer draw counted in N₁, so that the sum of s_p over p is E[N₁]. For the targets k = p and k = p − 1, the game is the same as with the top target until p is drawn as the pointer. If the learner then predicts 1, nature shows the same labels for both targets from then on, and each later draw of p is a mistake for exactly one of the two. After round ⌈T/2⌉ there are at least (dn² − 1)/(4d(n−2)) ≥ n/4 such draws in expectation, independently of the past. So the expected mistakes for the two targets add up to at least s_p n/4. Averaging over the two targets and over the n − 2 choices of p gives at least E[N₁]/8.

Together, the expected number of mistakes in the chain is at least (1/2)(1/2)(1/2)(E[N₀] + E[N₁]/8) ≥ n/1024. Summing over the d chains gives dn/1024 for the random target, hence for some fixed choice of the targets, the directions and the points p. ∎

**Theorem 2.** Let X be the disjoint union of d chains that are copies of the positive integers, and H the class of all products of thresholds {1, …, k}, 0 ≤ k ≤ ∞. H is closed under arbitrary intersections and has VC dimension d. If T ≥ 16d, use the chain game with n = ⌊√(T/d)⌋ ≥ 4 on the first n points of each chain, which gives at least dn/1024 ≥ √(dT)/1280, since n ≥ (4/5)√(T/d). If d ≤ T < 16d, let D be uniform on the first points of the d chains, let the target label each of them by a fair coin, and let nature always show the truth. Each first visit is a mistake with probability 1/2, and at least (1 − 1/e)d points are visited in expectation, so the expected number of mistakes is at least (1 − 1/e)d/2 > (1 − 1/e)√(dT)/8. ∎

**Theorem 3.** By the definition of ThD(H), there are ThD(H) points on which H contains all thresholds. Let n = min{ThD(H), ⌊√T⌋}. If n ≥ 4, use the chain game with d = 1, which gives at least n/1024 ≥ min{ThD(H), √T}/1280. If n < 4, take one point on which H has both labels, a random target, and the true label in round 1, which gives 1/2 mistake. ∎

## Lean

`lean/` proves the bound e√(dT) + 1 of Theorem 1 (Lean `v4.36.0-rc1`, Mathlib at revision `d875a8de5222f62cf1c2fafc7984588adadc990a`). There is no unproved premise, and `lean/axioms.txt` shows only `propext`, `Classical.choice` and `Quot.sound`.

- `Counting.lean`: steps 1 and 2. `card_free_orders_le`: at most d^k orders of k points of one member of the class are free.
- `Learner.lean`: the model and the closure algorithm. `mistakes_le_freeLen`: for all legal labels, the number of mistakes is at most a quantity that depends only on the points.
- `Numerics.lean`: the sum in step 3.
- `Main.lean`: `expected_mistakes_le`, the bound for independent points with a common law. The target and the labels may depend on all points. The measurability assumption is a hypothesis, and `measurableSet_freeSet` proves it for countable domains. Two examples show that the hypotheses hold together for the initial segments of the natural numbers with every law, and that a legal game with a mistake exists.

## Checks by computation

- `sim/chain_lemma.py`: the bound of step 2 on p(S), exactly, over all orders, for all sets in random intersection-closed families on six points. Equality occurs also for k > d.
- `sim/selective_replay.py`: the closure algorithm on d threshold chains. At T = 100000 and d = 16 a nature that hides large updates forces about 1695 mistakes on average, against about 149 with true labels only.
- `sim/lower_bound.py`: the nature of the chain game for d = 1 against five learners that start with the hypothesis 0, in the direction with |Z| ≥ (n−2)/2, with every label checked to be legal. At T = n² each learner makes at least 0.3 n mistakes on average for n = 16 and n = 32.
- `sim/constants.py`: the numerical steps with the constants e, 1/1024 and 1/1280 on a grid of d, n and T.

## Scope and limits

- The rate √(dT) is the worst case over intersection-closed classes of VC dimension d. For a single class the bounds are min{ThD(H), e√(dT) + 1} and min{ThD(H), √T}/1280, which can differ by a factor √d.
- For classes that are not intersection-closed, only Theorem 3 applies, and there the lower bound of [1] in terms of ExThD(H) can be larger when T is large.
- Not formalized: the bound ThD(H) in Theorem 1, Theorems 2 and 3, and the two variants with the bound d(1 + ln(T/d)).

## References

1. D. Dmitriev, H. Eskelund Franck, C. Heinzler, A. Sanyal. Learning in an echo chamber: online learning with replay adversary. SODA 2026. arXiv:2509.25135 (2025).
