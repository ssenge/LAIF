# Online strategic classification with randomized learners: the role of the logarithm of the degree

_29 December 2026_

Limits: the rate is determined up to constant factors for all horizons T ≤ dΔ²; for larger T a gap remains. Up to C · d ln Δ, with C = 2·10⁶, it is simply of order T. The statements are asymptotic in Δ: the range of the new lower bound with d and Δ, C · d ln Δ ≤ T ≤ dΔ^(1/4), is empty unless Δ is about 5·10³² or more. The constants are not optimized. There is no Lean proof.

## Problem

A learner classifies T agents, one per round. The agents live on the vertices of a known undirected graph G with maximum degree Δ, the manipulation graph. In each round the learner announces a distribution over classifiers, an adversary who sees this distribution picks an agent (x, y) with y = +1 or −1, and a classifier h is drawn and shown to the agent. If h(x) = +1, the agent stays at x. If h(x) = −1 and some neighbour of x is labelled +1 by h, the agent moves to such a neighbour; if there is none, it stays. If there are several, a fixed tie-breaking rule decides. The upper bounds hold for every such rule; in the graphs of the new lower bounds, ties go to the smallest candidate in a fixed order, as in [995]. The learner sees the final position z and the true label y, but not the original position x. It makes a mistake if h(z) ≠ y. This is the convention of [995] and [997]. The model of [996] differs slightly: there an agent may move to another positive vertex even if h(x) = +1. The graphs in [996, 997] are directed; the upper bound of Theorem 1 in [proof.md](proof.md) also holds for directed graphs of maximum out-degree Δ.

The sequence is realizable: some h* in a known class H makes no mistake on it. Let d be the Littlestone dimension of H [999], or let n be the size of H if H is finite. The question is how many mistakes in expectation a learner must make in the worst case over graphs and classes, as a function of T, d and Δ, or of T and n.

The model with randomized learners is from [995]. The main results of [996, 997] for online learning concern deterministic learners, but both papers also have statements on randomized ones. Appendix E of [996] shows that randomization helps on a star graph with Δ leaves, a single instance with d = 1: at most log Δ expected mistakes, against at least Δ−1 for deterministic learners. Theorem 21 of [997] is a lower bound that is listed below, and Proposition 30 of [997] is a regret bound of order √(d · Δ log Δ · T log T) in the agnostic setting for a learner that knows x and its neighbourhood. Instance-wise characterizations for randomized learners, that is for each pair of graph and class, are called an important open problem in [996]. This page treats the worst case over graphs and classes and does not solve that problem.

## Previous best bounds

| Setting | Lower bound | Upper bound |
|---|---|---|
| Littlestone dimension d, degree Δ | Ω(min{√(Td), dΔ}), Corollary 7 of [995] | O(min{√(Td ln Δ), dΔ ln Δ}), Theorem 4 and Corollary 5 of [995]; the second term uses a deterministic learner of [997], Theorem 9 |
| The same, for small T | Ω(min{T, d ln Δ}), from Theorem 21 of [997] (see below) | T, trivial |
| Finite class of size n | Ω(min{√T, n}), Theorem 6 of [995] | O(min{√(T ln n), n}), Theorem 3 of [995] |

Theorem 21 of [997] states a lower bound of d log Δ mistakes for any algorithm in the fully informative setting, where x is shown before the learner chooses h. It is proved there for deterministic learners and extended to randomized ones by a known technique. It carries over directly to the present model, because the learner in that setting sees more. So the rate Θ(T) for T up to order d ln Δ is known.

For larger T the two sides differ by logarithmic factors, both with d and Δ and for finite classes. The gap with d and Δ is visible by comparing Corollaries 5 and 7 of [995]; we do not claim that [995] states it as an open problem.

## Result

Write ℓ = min{ln Δ, ln(T/(d ln Δ))}. Here C = 2·10⁶ and Δ ≥ 2.

**Theorem.** The optimal expected number of mistakes, in the worst case over graphs of maximum degree Δ and classes of Littlestone dimension d, is

- Θ(T) for 1 ≤ T ≤ C · d ln Δ (known: the lower bound follows from Theorem 21 of [997], the upper bound is trivial),
- Θ( √( T d ln Δ / ℓ ) ) for C · d ln Δ ≤ T ≤ dΔ².

So the rate is determined up to constant factors for all T ≤ dΔ².

In particular the rate is Θ(√(Td)) for dΔ^c ≤ T ≤ dΔ², for every fixed c in (0,2), with constants that depend on c. The factor ln Δ is not needed there. This is a statement about growing Δ: for bounded Δ the factor is itself bounded.

**Finite classes.** For T ≥ C · ln n and n ≥ 2, the optimal expected number of mistakes in the worst case over graphs and classes of size n is

Θ( min{ √( T ln n / ln(1 + T/ln n) ), n } ).

For 1 ≤ T ≤ C · ln n it is Θ(T), by a standard argument.

| Statement | Range | Status |
|---|---|---|
| Upper bound 121 · √(T d ln Δ/ℓ) | T ≥ 24 d ln Δ | Proof.paper; new, to our knowledge |
| Lower bound Ω(√(T d ln Δ / ln(T/(d ln Δ)))) | C · d ln Δ ≤ T ≤ dΔ^(1/4) | Proof.paper; new, to our knowledge. At the bottom end, for T of order d ln Δ, it has the same order as the next row; the gain appears as T/(d ln Δ) grows |
| Lower bound min{T, d⌊log₂ Δ⌋}/2 | all T ≥ 1 | known up to the constant, Theorem 21 of [997]; Proof.paper for a short direct proof with an explicit constant on the same instance |
| Lower bound min{T, ⌊log₂ n⌋}/2 for finite classes | all T ≥ 1 | Proof.paper; standard argument |
| Lower bound Ω(√(Td)) | d ≤ T ≤ dΔ² | known, Corollary 7 of [995] |
| Upper bound 41 · √(T ln n / ln(T/ln n)) for finite classes | T ≥ 24 ln n | Proof.paper; new for this model, to our knowledge |
| Lower bound 0.001 · √(T ln n / ln(T/ln n)) for finite classes | 10⁶ · ln n ≤ T ≤ √n | Proof.paper; new for this model, to our knowledge |
| Upper bound n and lower bound Ω(min{√T, n}) for finite classes | all T | known, Theorems 3 and 6 of [995] |

**What is known.** The formula for finite classes is the rate of apple tasting, a classical model of online learning with one-sided feedback: Theorem 14 of [998] gives the upper bound min{T/2, 8√(T ln n / ln(1 + T/ln n)), n−1}, and Corollary 16 of [998] gives a matching lower bound up to a constant. The algorithm below keeps the structure of the learners in [995], and the lower bound extends the graph and the adversary of [995].

**What is added.** The new content, to our knowledge, is

- the transfer of this rate to classification on manipulation graphs, where the feedback depends on the classifier that is played;
- the lower bound for the strategic model, with a graph built from hyperplanes over a finite field;
- the removal of the factor ln Δ for T between dΔ^c and dΔ², and the exact dependence on it, up to constants, for smaller T.

## Idea of the proof

**Upper bound.** As in [995], the learner keeps weighted experts and plays the all-positive classifier with a small probability q, because then the agent does not move and its position is seen. Three changes save the logarithm.

1. Otherwise the learner draws two experts and labels a vertex positive if at least one of them does. On an agent with y = +1 this errs only if both experts err.
2. The learner also updates after every negative prediction, since the agent did not move in that case either.
3. The weight of a wrong expert is reduced by the factor 1/Δ instead of 1/2. The total budget is still of order d ln Δ, because a wrong expert may be split over up to Δ+1 vertices anyway. But a round in which almost all experts are wrong now reduces the logarithm of the weight by up to ln Δ instead of ln 2.

Together, the error probability in a round is at most a constant times the expected drop of the logarithm of the total weight, divided by qL with L = min{ln(1/q), ln Δ}. Summing over the rounds and choosing q gives the bound.

**Lower bound.** The hypotheses are singletons on the points of F_r^k, with one hidden point j. For every set H_(u,w) = {p: u·p + w = 0} there is a vertex that is adjacent to all points outside this set. For u ≠ 0 the set is a hyperplane; for u = 0 it is empty or the whole space, and these cases are kept because they make the probabilities below exact. The adversary shows agents with label −1 at the vertices of random sets H_(u,w) that contain j. If the learner labels a point a ≠ j positive, it errs with probability 1 − 1/r, and then it learns only that a was outside the set. For a random set of this family, the events that it contains a and that it contains j are independent, so this observation carries no information on j beyond a ≠ j. The learner gets real information only when a lies in the set, which has probability 1/r, or when it plays a classifier of a different shape, which the adversary punishes in the way of [995]. One such event changes the likelihood of a hidden point by a factor of at most r, so of order ln n / ln r events are needed. This forces of order r ln n / ln r mistakes, and the best r satisfies r² ≈ (T/ln n) ln(T/ln n).

**Small T.** On the instance of Theorem 21 of [997], for d = 1, the adversary shows the centres of ⌊log₂ Δ⌋ stars, one per round. The labels are the binary digits of a random hidden index, so they are independent fair bits, and every classifier errs with probability 1/2 in each of the first ⌊log₂ Δ⌋ rounds. After that the index is determined and nothing more is claimed. For general d the adversary uses d disjoint copies, which gives d⌊log₂ Δ⌋ such rounds.

## Proof

See [proof.md](proof.md).

## Scope and open questions

- The setting is realizable, the graph is known, the learner may play any classifier, and mistakes on both labels count. The adversary sees the distribution of the learner before it picks the agent. This is the model of [995].
- The bounds are worst-case over graphs and classes. They do not give the optimal rate for each single pair of graph and class.
- For T > dΔ² the lower bound is Ω(dΔ), by Corollary 7 of [995], and the upper bound is O(min{√(Td), dΔ ln Δ}). Here dΔ ln Δ is Corollary 5 of [995], and √(Td) follows from Theorem 1 in [proof.md](proof.md), with Theorem 4 of [995] for bounded Δ. The optimal rate in this range is open, to our knowledge.
- For T ≤ C · d ln Δ the rate Θ(T) means that no learner can avoid a constant fraction of mistakes; since C is large, the constants in this range are far apart near its upper end. For Δ below about 5·10³² the new lower bound with d and Δ has an empty range, and the lower bound in the theorem is Corollary 7 of [995].
- The agnostic setting is not treated here.

## Status and checks

Proof.paper: complete written proofs of the new bounds in [proof.md](proof.md). They use Theorems 3, 4 and 6, Corollaries 5 and 7 and Lemma 11 of [995] as stated there. No part is formalized in Lean.

A script, [code/verify.py](code/verify.py), checks the one-round inequality and the choice of parameters on grids, the weight identity in runs of the algorithm on small random graphs, the properties of the hyperplane graph exactly for small r and k, and the lower bound for small T exactly for all prediction rules on small instances. It uses the Python standard library only and takes a few seconds. The output is in [code/verify.log](code/verify.log).
