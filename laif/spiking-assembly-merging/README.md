# When do two similar stimuli get the same assembly?

24 December 2026

In the assembly model of [1] a stimulus makes a set of k of the n neurons of a brain area fire again and again, its assembly, and connections between neurons that fire one after the other become stronger by a factor 1 + β. Do similar stimuli get similar assemblies? For two stimuli with a share ρ of common neurons it is shown in [1] (Theorem 3) that the first sets that fire, without plasticity, overlap in a share of about (k/n)^{(1−ρ)/(1+ρ)}, up to logarithms. If the stimuli are shown one after the other with plasticity, the stable parts of the two assemblies are stated in [1] to share at least a constant fraction of this overlap, and a large overlap of the assemblies is expected there, in accordance with simulations. In [3] (Theorem 4) stimuli are random samples from two classes whose cores share a fraction ρ. There it is stated that the two assemblies share at most ρk neurons, under a condition on the average weight of the edges from the first stimulus to its assembly. If this average is understood as the mean input from the stimulus divided by pk, then for fixed stimuli, small p and n → ∞ the condition becomes ρ < ρ\* with the threshold ρ\* below. For how many assemblies the overlaps can be maintained is asked in [1] (Section 6, question 7).

We determine the overlap of the two assemblies for two fixed stimuli, when each of them is shown for a constant number of steps. In the limit of large n it is all or nothing. There is a sharp threshold

 ρ\* = 1/(1 + (√2 − 1)Tβ/β\*),

where T is the number of steps for which each stimulus is shown and β\* is the plasticity above which a single assembly forms [2]; we assume that β/β\* is a constant larger than 1. If ρ < ρ\*, the two assemblies have almost no neuron in common. If ρ > ρ\*, they agree in almost all neurons. So for every fixed ρ ≠ ρ\* the share of common neurons goes to 0 or to 1, and more training makes it harder to keep similar stimuli apart.

| Two stimuli with a share ρ of common neurons, shown one after the other for T steps each | Previous best bound | Here |
|---|---|---|
| Upper bound for the overlap, ρ < ρ\* | ρk common neurons, for random samples from two classes, under a condition that corresponds to ρ < ρ\* [3] | at most kn^{−c} common neurons, and for the first sets at most k(k/n)^{(1−ρ/ρ\*)²/(1−ρ²) − o(1)} (Theorem 1) |
| Lower bound for the overlap, ρ > ρ\* | a constant fraction of k(k/n)^{(1−ρ)/(1+ρ)}, up to logarithms [1] | k − kn^{−c} common neurons (Theorem 1) |

Without plasticity ρ\* would be 1, and the exponent (1 − ρ)²/(1 − ρ²) = (1 − ρ)/(1 + ρ) is the one of [1].

To our knowledge the merging above ρ\*, which makes the threshold sharp, and the bound kn^{−c} below it are new.

## Model

There are n neurons in the area and two stimuli a and b, sets of k stimulus neurons each, which have ρk neurons in common. Every edge from a stimulus neuron to a neuron of the area, and every directed edge between two different neurons of the area, is present with probability p, independently. All weights are 1 at the start.

First stimulus a is shown for T steps, then stimulus b for T steps. When a stimulus is shown, its neurons fire at the times 0, ..., T − 1, and no neuron of the area fires at time 0. At time t + 1 the k neurons of the area with the largest input fire, where the input is the sum of the weights of the edges from the stimulus neurons and from the neurons of the area that fired at time t. Ties are broken by a random order. If i fires at time t and j at time t + 1, the weight of an edge from i to j is multiplied by 1 + β. The weights are not normalized. Let A_t and B_t be the sets that fire at time t for a and b, 1 ≤ t ≤ T.

**Assumptions.** 0 < c_0 < 1, 0 < p ≤ 1/2, δ > 0, B > 1, 0 < ρ < 1 and the integer T ≥ 1 are constants, n^{c_0} ≤ k ≤ n^{1−c_0}, and (1 + δ)β\* ≤ β ≤ Bβ\* with β\* = (√2 − 1)√(2(1 − p) ln(n/k)/(pk)). The ratio β/β\* is a constant. "Whp" means with probability 1 − o(1) as n → ∞.

**Theorem 1.** *There is a constant c > 0 such that whp the following holds.*

- *If ρ < ρ\*, then |A_1 ∩ B_1| ≤ k(k/n)^{(1−ρ/ρ\*)²/(1−ρ²) − o(1)}, and |A_s ∩ B_t| ≤ kn^{−c} for all s, t ∈ {1, ..., T}. If stimulus a is shown alone after that, the set that fires at time 1 agrees with A_1 up to kn^{−c} neurons.*
- *If ρ > ρ\*, then |A_s ∩ B_t| ≥ k − kn^{−c} for all s, t ∈ {1, ..., T}.*

Without plasticity the first sets of a and b share at most kn^{−c} neurons for every constant ρ < 1, as in [1]: this is the second tail bound below with u = 1 − ε_1. So the merging is an effect of the strengthened edges from the common neurons.

Status: Proof.paper, with simulations. Not formalized in Lean.

## Idea

Measure inputs from k neurons by their deviation from the mean pk in units of λs, where s² = p(1 − p)k and λ² = 2 ln(n/k). A neuron fires at time 1 if its deviation is about 1 or more. A neuron of A_1 has deviation 1 for stimulus a, so on average it has deviation ρ for stimulus b. Its edges from the common neurons were strengthened T times, which adds ρbT, where b = (√2 − 1)β/β\*. So the neurons of A_1 fire for b if ρ(1 + bT) > 1.

## Proof

**Notation.** r = n/k, λ = √(2 ln r), s = √(p(1 − p)k), b = βpk/(λs) = (√2 − 1)β/β\*. So ρ\* = 1/(1 + bT), and b ≥ (√2 − 1)(1 + δ). We have λ/s → 0 and β → 0 like a power of n, up to logarithms. For a neuron j let x_j^a, x_j^b be the numbers of its edges from the stimuli a, b, minus pk and divided by λs. For a set O of k neurons of the area let y_j(O) = (e(O, j) − pk)/(λs), where e(O, j) is the number of edges from O to j. The *score* of j is its input minus the mean of its input for weights 1, divided by λs. That neurons have no edges to themselves changes scores by o(1) only. We say that a statement holds for *almost all* neurons of a set if it fails for at most kn^{−c} of them, with a constant c > 0. Only a constant number of such statements is used, and c may get smaller each time. Let ε > 0 be a constant that is small compared with δ, b, |ρ − ρ\*| and 1 − ρ, and let ε_1 > 0 be a constant that is small compared with ε².

**Tails.** By Chernoff's bound, since λ/s → 0, for constants, and for a set O that is independent of the edges in the area

- P(x_j^b ≥ u) = P(x_j^a ≥ u) = r^{−u²+o(1)} for u > 0, and P(x_j^b + y_j(O) ≥ u) = r^{−u²/2+o(1)};
- P(x_j^a ≥ 1 − ε_1 and x_j^b ≥ u) ≤ r^{−1−(u−ρ)²/(1−ρ²)+O(ε_1)} for ρ < u < 1/ρ, and the same bound holds for x_j^b ≤ u with u < ρ. This is the tail of two numbers with variance 1 and covariance ρ, in the units above;
- P(x_j^a ≥ 1 − ε_1 and x_j^b + y_j(O) ≥ u) ≤ r^{−1−(u−ρ)²/(2−ρ²)+O(ε_1)} for ρ < u < 2/ρ.

By Markov's inequality, whp the numbers of neurons with these properties are at most n times these bounds times ln n, and ln n = r^{o(1)}.

**Small changes of a set.** We use Lemma 1 of [2]: whp for all sets O of at most c_1k neurons all but C|O|(|O|/k + (ln n)/√(pk)) neurons j satisfy |e(O, j) − p|O|| ≤ ελs. So if O and O' are sets of k neurons that differ in at most kn^{−c} neurons, then |y_j(O) − y_j(O')| ≤ 2ε for almost all j, that is, for all but kn^{−c} neurons.

**Stimulus a.** In the proof of Theorem 1 of [2] it is shown that whp |A_2 \ A_1| ≤ 2kr^{−c}, and that from then on the number of new neurons falls by a factor of at least ln n in every step. So whp all sets A_1, ..., A_T agree with A := A_1 up to kn^{−c} neurons. Let f_j ≤ T be the number of times t with j ∈ A_t. So f_j = T for almost all j ∈ A, and the set D of the neurons j ∉ A with f_j ≥ 1 has at most kn^{−c} elements. Also x_j^a ≥ 1 − ε_1 for all j ∈ A, since more than k neurons have this property. The set A depends on the edges from the stimulus a only.

**The first step of b.** The edges from the ρk common neurons to j have the weight (1 + β)^{f_j}. Their number is ρpk + O(λs) for all j, and β = o(1), so the score of j is

 x_j^b + ρbf_j + o(1). (1)

At least 2k neurons have x_j^b ≥ 1 − ε_1/2, so all neurons in B_1 have a score of at least 1 − ε_1, up to o(1). And x_j^b ≤ 1 + ε for all but kn^{−c} neurons j of the area.

Let B' be the set of the k neurons with the largest input if the weights (1 + β)^{f_j} of the edges from the common neurons are replaced by (1 + β)^T for j ∈ A and by 1 for j ∉ A. If the inputs of q neurons are changed, the set of the k best ones changes in at most q neurons. So B_1 and B' differ in at most kn^{−c} neurons. The set B' depends on the edges from the stimuli only, so it is independent of the edges in the area.

**Case ρ < ρ\*.** Then ρ(1 + bT) < 1.

*Step 1.* A neuron j ∈ A ∩ B_1 has x_j^b ≥ 1 − ρbT − 2ε, and this is larger than ρ by a constant. So by the second tail bound with u = 1 − ρbT − 2ε whp A ∩ B_1 has at most kr^{−(u−ρ)²/(1−ρ²)+O(ε_1)+o(1)} elements. This is at most kn^{−c}, and since ε can be any small constant and 1 − ρbT − ρ = 1 − ρ/ρ\*, it gives the first bound of the theorem.

*Later steps.* We show by induction that B_t agrees with B_1 up to kn^{−c} neurons, for t = 1, ..., T. Suppose this holds for 1, ..., t < T.

- Almost all j ∈ B_1 were in all of B_1, ..., B_t. For these all edges from b were strengthened t ≥ 1 times, which adds at least b − o(1) to the score. Since B' is independent of the edges in the area, y_j(B') ≥ −ε for almost all j ∈ B', and so y_j(B_t) ≥ −3ε for almost all j ∈ B_1. So almost all neurons of B_1 have a score of at least 1 + b − 5ε at time t + 1. Here x_j^b ≥ 1 − ε holds for all neurons of B_1 \\ (A ∪ D), hence for almost all of B_1.
- Let j ∉ A ∪ D and let j be in none of B_1, ..., B_t. All weights of its edges are 1, and its score is x_j^b + y_j(B_t) ≤ x_j^b + y_j(B') + 2ε for almost all j. This is at most √2 + 4ε for all but kn^{−c} neurons j, by the first tail bound.
- Let j ∈ A, and let j be in none of B_1, ..., B_t. Its edges from B_t have the weight 1, except for those from B_t ∩ (A ∪ D), which has at most kn^{−c} elements. These edges add at most 2Tβkn^{−c} = o(λs) to the input. So its score is at most x_j^b + ρbT + y_j(B_t) + o(1). By the third tail bound, for almost all j ∈ A this is at most ρ + ρbT + 4ε < 1 + 4ε.

Since 1 + b ≥ √2 + (√2 − 1)δ, the scores of almost all neurons of B_1 are larger than those of all but kn^{−c} other neurons. So B_{t+1} agrees with B_1 up to kn^{−c} neurons.

So |A_s ∩ B_t| ≤ kn^{−c} for all s and t.

*Stimulus a again.* Let a be shown alone after that. At time 1 almost all neurons of A have a score of at least 1 + bT − 2ε. For almost all j ∈ B_1 the score is x_j^a + ρbT + o(1), and by the second tail bound with a and b exchanged it is at most ρ(1 + bT) + 2ε < 1 for almost all of them, since x_j^b ≥ 1 − ε_1 − o(1) for almost all of them. All but kn^{−c} of the other neurons have a score of at most 1 + ε. So the set that fires agrees with A up to kn^{−c} neurons.

**Case ρ > ρ\*.** Then ρ(1 + bT) > 1. We show by induction that B_t agrees with A up to kn^{−c} neurons.

*Step 1.* By the second tail bound x_j^b ≥ ρ − ε for almost all j ∈ A. So by (1) almost all neurons of A have a score of at least ρ(1 + bT) − 2ε > 1 + ε, and all but kn^{−c} neurons outside of A have a score of at most 1 + ε.

*Later steps.* Suppose that B_1, ..., B_t agree with A up to kn^{−c} neurons, t < T. The set A is independent of the edges in the area, so y_j(B_t) ≥ −3ε for almost all j ∈ A. Almost all j ∈ A were in B_1, ..., B_t and in A_1, ..., A_T. Their edges from the common neurons have been strengthened T + t times, the others from b at least t ≥ 1 times, and those from almost all of B_t at least T − 1 times. So their score is at least

 ρ + ρbT + b + b(T − 1) − 6ε > 1 + bT − 6ε ≥ 1 + b − 6ε > √2 + 4ε.

All but kn^{−c} neurons outside of A have a score of at most √2 + 4ε, by the first tail bound with O = A. So B_{t+1} agrees with A up to kn^{−c} neurons. ∎

## Simulations

The whole process with n = 2000, k = 60, p = 1/2, five runs for each row. The table shows the mean of |A_T ∩ B_T|/k:

| β/β\* | T | ρ\* | ρ = 0 | 0.05 | 0.1 | 0.2 | 0.3 | 0.5 | 0.8 |
|---|---|---|---|---|---|---|---|---|---|
| 1.2 | 3 | 0.40 | 0.04 | 0.09 | 0.16 | 0.45 | 0.69 | 0.95 | 1.00 |
| 1.2 | 8 | 0.20 | 0.09 | 0.86 | 1.00 | 1.00 | 1.00 | 1.00 | 1.00 |
| 3 | 3 | 0.21 | 0.02 | 0.23 | 0.64 | 0.95 | 1.00 | 1.00 | 1.00 |

These sizes are far from the limit: β is not small, and even unrelated stimuli merge for longer training (for β = 3β\*, T = 8 the mean at ρ = 0 is 0.60).

For the first step of stimulus b only the edges from the stimuli matter, so larger n can be reached. With k = 10⁴ and p = 1/2 the table shows the ρ for which half of A_1 fires, from one search by bisection for each entry:

| β/β\* | T | n = 10⁵ | n = 10⁶ | n = 10⁷ | ρ\* |
|---|---|---|---|---|---|
| 1.2 | 3 | 0.30 | 0.35 | 0.36 | 0.40 |
| 1.2 | 8 | 0.14 | 0.16 | 0.17 | 0.20 |
| 3 | 3 | 0.15 | 0.17 | 0.18 | 0.21 |

The values approach ρ\* slowly from below. At all these sizes the overlap grows gradually with ρ, and overlaps between 0 and 1 are common near ρ\*. The jump is a statement about the limit of large n.

Run: `python sim/two_stimuli.py` and `python sim/first_step.py`

## Scope

- The theorem is asymptotic, for constant T, ρ and β/β\*. The case ρ = ρ\* is not covered.
- It is about two stimuli, shown one after the other, without normalization of the weights. For more stimuli it does not count how many assemblies can be stored.
- If ρ < ρ\*, it covers the first step of the recall by stimulus a, not the later ones.

## References

[1] C. H. Papadimitriou, S. S. Vempala. Random projection in the brain and computation with assemblies of neurons. ITCS 2019, LIPIcs 124, article 57. doi:10.4230/LIPIcs.ITCS.2019.57

[2] Assemblies of neurons: a sharp phase transition in the plasticity. [spiking-assembly-support](../spiking-assembly-support/)

[3] M. Dabagia, C. H. Papadimitriou, S. S. Vempala. Assemblies of neurons learn to classify well-separated distributions. COLT 2022. arXiv:2110.03171
