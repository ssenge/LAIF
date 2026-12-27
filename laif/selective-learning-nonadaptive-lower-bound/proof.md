# Proof: a lower bound Ω(loglog n/log n) for non-adaptive selective learning with two models

Numbers refer to the reference list of the root README; [661] is the source of the model (selective learning) and of Theorems 1 and 2 quoted below.

## 1. Setting

Two models with rewards (1 + D_s)/2 and (1 − D_s)/2 in round s, so the gap is D_s ∈ [−1, 1]; n = T rounds in the sequence. The learner (full information) chooses a window [t, t + w) and a model î; the excess risk is E[max_i Σ_(window) X_(s,i)/w − Σ_(window) X_(s,î)/w] = E[(sum over the window of D_s)/w if î is the worse model, 0 otherwise]. Non-adaptive: (t, w) is independent of the data (it may be random); î may depend on the whole past before the window. Zero rewards for additional models give the statement for any |L| ≥ 2.

## 2. The instance

Let M = ⌈log₂ T⌉ + 2, 2^κ ∈ [2(M + 2), 4(M + 2)) and x₀ = 2^(−κ) > 1/(4(M + 2)). Take a binary tree with 2^M leaves. Node values: a zero node has children (s x₀, −s x₀) with s a fresh uniform sign; a node of value s 2^k x₀ (state k < κ) has children 0 and s 2^(k+1) x₀ in random order; a node of value ±1 (state κ) has two equal children. Children average to the parent, so the value of a node equals the average of the leaves below it. The root is zero with probability 1/3, in state k < κ with probability 2^(−k)/3 and a uniform sign, else in state κ. The gap sequence D is a random cyclic interval of length T of two independent copies of the leaf row, with uniform shift, so the start t sits at a uniform position of a tree, independent of the values.

**Occupancy.** For a fixed node at depth d ≤ M and k < κ: P(state k) ≥ 2^(−k)/6. *Proof.* Without the cap at κ the law (1/3; 2^(−k)/3) is stationary: zero → state 0; state k → k + 1 or zero, each with probability 1/2. By a union bound the uncapped chain ever reaches a state ≥ κ with probability q ≤ 2^(1−κ)/3 + M 2^(−κ)/3 = (M + 2) 2^(−κ)/3 ≤ 1/6. To be in state k < κ afterwards it must first return to zero, and from a zero node the chance of being in state k at a given later depth is at most 2^(−k). So P(state k, cap never reached) ≥ 2^(−k)(1/3 − q) ≥ 2^(−k)/6. ∎

**Hidden nodes.** The nonzero run of a node in state k starts either at the root or at a child N of a zero node. Call the node *hidden* if the run starts at the root or N is a left child. Left/right positions on the path of a uniform node are independent of the states, so P(state k and hidden) ≥ 2^(−k)/12. For a hidden node everything to its left is independent of the run's sign s: the nodes to the left of N are independent of s, and the left siblings inside the run are zero nodes with fresh content.

**Partial sums.** For a zero node of size S, a prefix or suffix of its leaves has E|sum| ≤ 2S x₀. Indeed E|value| grows by at most x₀ per level, so it is at most i x₀ at relative depth i; a prefix has at most one maximal node of each depth, and Σ_i i 2^(−i) = 2.

## 3. Theorem 1 and its proof

**Theorem 1.** For every learner as in Section 1 some fixed sequence of this kind has excess risk at least (log₂(M + 2) − 4)/(6144 (M + 2)).

*Proof.* It suffices to bound the expected loss for fixed (t, w) averaged over the instance, because (t, w) is independent of the data; averaging over the instance then gives a fixed bad sequence. Let 2^m ≤ w < 2^(m+1) and let P be the tree node of size 2^(m+2) containing t (its size is at most 2^M since w ≤ T), with children L′, R′ of size 2^(m+1). Event E: t is the first position of R′ or one of the ⌈2^(m−1)⌉ − 1 positions before it; P(E) ≥ 1/8. On E the window lies in L′ ∪ R′ and contains the first max(1, 2^(m−1)) positions of R′; call this node Q (depth 1 or 2 below R′).

For 3 ≤ k ≤ κ − 3 and x = 2^k x₀ let G_k be the event: E holds, P is in state k and hidden, L′ = 0 (so R′ = 2s x), and Q is nonzero. Then P(G_k) ≥ (1/8)(2^(−k)/12)(1/2)(1/4), since the four factors are independent choices. On G_k the window sum of D is sV + N, where V ≥ 0 is the run part; it contains Q, whose sum is |R′| · 2x = 2^(m+2) x, so V/w ≥ 2x. The part N comes from zero nodes: those fully inside the window sum to 0, and only L′ (its suffix from t) and at most one maximal zero node in R′ are cut, so E|N|/w ≤ 4|R′|x₀/w ≤ 8x₀ by the partial-sum bound. The sign s is independent of V, N, the past and the learner's coins. Whichever model is chosen, one of the two signs makes it the worse one with loss at least (V − |N|)/w. So the expected loss on G_k is at least (1/2)(2x − 8x₀) = x − 4x₀ ≥ x/2.

The events G_k are disjoint. The total is at least Σ_(k=3)^(κ−3) (2^(−k)/768)(2^k x₀/2) = (κ − 5) x₀/1536 ≥ (log₂(M + 2) − 4)/(6144 (M + 2)). ∎

## 4. Corollary 2

By Theorem 1 of [661] the non-adaptive upper bound is O((loglog|L| + loglog n)/log n), and by Theorem 2 case (1) of [661] every non-adaptive learner has excess risk Ω(min{loglog|L|/log n, 1}). Theorem 1 adds Ω(loglog n/log n) for every |L| ≥ 2 (models that never beat the two are added). The maximum of the two lower bounds is of the same order as the sum in the upper bound. This holds for n ≥ 4 and |L| ≥ 2: Theorem 1 is positive only for n > 2^12, and for 4 ≤ n ≤ 2^12 a constant lower bound follows from a short argument with random signs. ∎

## 5. Why it does not cover adaptive learners

The rate comes from hidden nodes only. After a left child of value ±2^i x₀ with i ≥ 1, a learner that knows the block positions has zero excess risk on the right sibling, so a learner that may choose the window from the data can wait for such a node. So for adaptive learners another instance, or an adaptive algorithm with excess risk O(1/log n), is needed; for them only 1/log n ≲ error ≲ loglog n/log n is known.
