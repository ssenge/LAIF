# One assembly captures all stimuli: the capacity of a brain area without normalization

23 December 2026

In the assembly model of [1] a brain area with n neurons learns a stimulus: the k neurons with the largest input fire in every step, connections between neurons that fire one after the other become stronger by a factor 1 + β, and after some steps one fixed set of k neurons fires, the *assembly* of the stimulus. How many assemblies a brain area can hold is asked in [1] (Section 6, question 7, in terms of overlaps). In [2] up to n/(2k) assemblies of a sequence are stored, with weights that are normalized after each round, and simulations there store more than n/k. A normalization or a slow fading of the weights (*homeostasis*) is part of the model in [1, 2, 3]. It is noted in [1] that the system is severely limited without it, since it cannot erase information, and in [3] that it interferes only minimally with the phenomena studied there.

So the model without any normalization is not the one that [1, 2, 3] have in mind. This page makes precise what goes wrong in it, and how a normalization changes the fate of a second stimulus. Without normalization, and if the stimuli are shown long enough, all of them end in the assembly of the first one as soon as k is a little larger than √n. The size k ≈ √n is the one suggested in [1].

| Second and later stimuli, shown for T ≥ C(ln n)/β steps | Previous best bound | Here |
|---|---|---|
| No normalization, √(3n ln n) ≤ k ≤ n^{1−c} | none stated | all stimuli up to number n end in the assembly of the first one, so there is one assembly (Theorem 1) |
| No normalization, any k from n^c to n^{1−c} | none stated | the second stimulus ends in the assembly of the first one with probability at least 1 − (1 − k/n)^k − o(1), which is about 1 − e^{−k²/n} (Theorem 1) |
| All weights that arrive at a neuron are normalized after the first stimulus | none stated for this question | no neuron of the first assembly fires for the second stimulus (Theorem 2) |

To our knowledge these statements are new.

## Model

There are n neurons in the area and m stimuli, m ≤ n, each with its own k stimulus neurons. Every edge from a stimulus neuron to a neuron of the area and every directed edge between two different neurons of the area is present with probability p, independently. All weights are 1 at the start.

The stimuli are shown one after the other, each for T steps. When stimulus a is shown, its neurons fire at the times 0, 1, ..., T − 1, and no other neuron fires at time 0. At time t + 1 the set A_{t+1}^{(a)} of the k neurons of the area with the largest input fires, where the input of j is the sum of the weights of its edges from the stimulus neurons and from A_t^{(a)} (for t ≥ 1). Ties are broken by a uniformly random order of the neurons that is drawn anew in every step, independently of everything else. If i fires at time t and j at time t + 1, the weight of an edge from i to j is multiplied by 1 + β after that. The weights are kept for the next stimulus. We write A^{(a)} = A_T^{(a)} for the final set.

**Assumptions.** Let 0 < c_0 < 1/2, 0 < p ≤ 1/2, δ > 0 and B > 1 be constants, n^{c_0} ≤ k ≤ n^{1−c_0}, and (1 + δ)β\* ≤ β ≤ Bβ\* with

 β\* = (√2 − 1) · √( 2(1 − p) ln(n/k) / (pk) ).

This is the range in which a single stimulus leads to one fixed set, by Theorem 1 of [4]. (There a fixed order is used for ties. The proof holds for every order that does not depend on the edges, also for a new one in each step.) "Whp" means with probability 1 − o(1) as n → ∞. Note that β goes to 0 like √((ln n)/k), so β ln n → 0.

**Theorem 1.** *There is a constant C such that the following holds for T ≥ C(ln n)/β, without normalization.*
*(a) If k ≥ √(3n ln n), then whp A_t^{(a)} = A^{(1)} for all stimuli a = 2, ..., m and all t with 4 ≤ t ≤ T.*
*(b) In general, A^{(2)} = A^{(1)} with probability at least 1 − (1 − k/n)^k − o(1).*

**Theorem 2.** *There is a constant C such that the following holds for T ≥ C(ln n)/β. After the first stimulus let all weights of the edges that arrive at a neuron of the area, from all stimuli and from the area, be multiplied by a common factor for this neuron such that their sum is what it was at the start. Then whp no neuron of A^{(1)} fires while the second stimulus is shown.*

Status: Proof.paper, with simulations. Not formalized in Lean.

## Idea

While a stimulus is shown for a long time, the edges inside its assembly A become stronger in every step, up to weights that are larger than any sum of ordinary weights. A new stimulus first selects a random set of k neurons. If this set contains a single neuron i of A, the strong edges from i bring about pk neurons of A to fire in the next step, and these bring all others. A random set of k neurons meets A with probability about 1 − e^{−k²/n}. A normalization of all weights after the first stimulus makes the neurons of A deaf to the second one, because their weight is concentrated on the edges from the old stimulus and from A.

## Three facts

Let A = A^{(1)}, L = ⌈ln n⌉ and q = ⌈3(ln n)/p⌉.

**(F1)** *Whp there is a number c > 0 such that A_t^{(1)} = A for all t with L ≤ t ≤ T, and |A \ A_1^{(1)}| ≤ 4k(k/n)^c.* This is Theorem 1 of [4] and its proof, where the numbers d_t of new neurons in step t ≥ 2 add up to at most 4k(k/n)^c.

**(F2)** *Whp every neuron i of the area has at least pk/3 edges to A, and at least pk/3 edges from A.* The set A_1^{(1)} depends only on the edges from the first stimulus. So the numbers of edges between i and A_1^{(1)} are binomial with k or k − 1 trials, and by Chernoff's inequality they are at least pk/2 for all i, whp. By (F1) they change by at most 4k(k/n)^c = o(pk) if A_1^{(1)} is replaced by A.

**(F3)** *Whp for every set S of at least pk/3 neurons of the area, all but fewer than q neurons j have an edge from S.* It is enough to consider sets of size s = ⌈pk/3⌉. The probability that q given neurons j have no edge from S is at most (1 − p)^{q(s−1)} (the −1 is for j ∈ S). So the probability that S and q such neurons exist is at most n^s n^q e^{−pq(s−1)} ≤ n^{s+q−3(s−1)}, which is o(1), since q is much smaller than s.

## Proof of Theorem 1

Let H = (1 + β)^{T−L−1}. After the first stimulus, all edges inside A have a weight of at least H, by (F1). All other edges in the area have a weight of at most (1 + β)^{L}, since they became stronger only at times up to L. Call the edges inside A *heavy*.

**Claim.** Suppose that before stimulus a ≥ 2 is shown the heavy edges have weights of at least H_a = H(1 + β)^{(a−2)(T−4)}, and that all edges to neurons outside of A have weights of at most h_a = (1 + β)^{L+3(a−2)}. Suppose that A_1^{(a)} contains a neuron i ∈ A. Then A_t^{(a)} = A for 4 ≤ t ≤ T, and the same bounds hold for a + 1.

*Proof of the claim.* An edge to a neuron j becomes stronger only when j fires. Let j ∉ A, and suppose that j has fired at most three times for stimulus a up to some time. Then its input is at most 2k h_a(1 + β)^3. A neuron with an edge from a neuron that has just fired, and this edge is heavy, has an input of at least H_a. We have H_a > 2k h_a(1 + β)^3 for all a ≥ 2 if T − 4 ≥ 3 and

 T − L − 1 > ln(2k)/ln(1 + β) + L + 3,

which is true for T ≥ C(ln n)/β. So as long as no neuron outside of A has fired more than three times, the neurons with a heavy edge from the set that has just fired have a larger input than all neurons outside of A.

- *Time 2.* By (F2) at least pk/3 neurons of A have an edge from i, which is heavy. So A_2^{(a)} contains at least pk/3 neurons of A. (There are at most k neurons with a heavy edge from A_1^{(a)}, because all of them are in A, and so all of them fire.)
- *Time 3.* By (F3) all but fewer than q neurons of A have a heavy edge from A_2^{(a)} ∩ A. So |A_3^{(a)} ∩ A| > k − q.
- *Time 4.* By (F2) every neuron of A has at least pk/3 > q edges from A, so it has a heavy edge from A_3^{(a)} ∩ A. So A_4^{(a)} = A.
- *Later times.* If A_t^{(a)} = A, then every neuron of A has a heavy edge from A_t^{(a)}, and so A_{t+1}^{(a)} = A.

Neurons outside of A fire only at the times 1, 2 and 3, so the edges to them become stronger at most three times. The edges inside A become stronger at the times 5, ..., T, and they never become weaker. This gives the bounds for a + 1. ∎

The bounds hold for a = 2. At time 1 only the neurons of stimulus a have fired, and the edges out of them have their first weight 1 and are independent of all other edges and of everything that happened before. So, given everything that happened before, A_1^{(a)} is a uniformly random set of k neurons, by symmetry and since the order for ties is new. It does not meet A with probability at most (1 − k/n)^k ≤ e^{−k²/n}. This proves (b). If k² ≥ 3n ln n, this probability is at most n^{−3}, and the sum over all a ≤ n is at most n^{−2}. So (a) follows by induction over a. ∎

## Proof of Theorem 2

Let m be the number of stimuli, so at most n + mk ≤ 2n² edges arrive at a neuron. Let j ∈ A. By (F2) an edge from A arrives at j, and its weight after the first stimulus is at least H. So the common factor for j is at most 2n²/H. The edges from the second stimulus to j had weight 1, and the edges from neurons outside of A to j had weights of at most (1 + β)^L ≤ 2. So after the normalization all these weights are at most 4n²/H, which is less than 1/(8k) if T ≥ C(ln n)/β with a suitable C.

For a neuron j ∉ A all weights after the first stimulus are at most (1 + β)^L ≤ 2, so the common factor is at least 1/2. Whp at least k neurons outside of A have an edge from the second stimulus. So their input is at least 1/2 at all times, as weights do not decrease while a stimulus is shown.

Suppose that no neuron of A has fired up to time t for the second stimulus. Then the edges to neurons of A have not become stronger, and the input of j ∈ A at time t + 1 comes from at most 2k edges with weights below 1/(8k). So it is less than 1/4, and at least k neurons outside of A have a larger input. So no neuron of A fires at time t + 1. ∎

## Simulations

`sim/capacity.py` shows 12 stimuli to an area with n = 2000 neurons and p = 1/2, with one random order for ties for each stimulus. The table shows how many of the 11 later final sets are equal to the first one, the mean overlap with the first one, and the number of neurons that are in some final set, in units of k. "Area" means that only the weights from inside the area are normalized.

| k | β | T | Normalization | Equal to the first | Mean overlap | Neurons used |
|---|---|---|---|---|---|---|
| 220 | 0.2 | 60 | none | 11 of 11 | 1.00 | 1.00 |
| 220 | 0.2 | 60 | area | 5 of 11 | 0.51 | 1.90 |
| 220 | 0.2 | 60 | all | 0 of 11 | 0.00 | 9.00 |
| 45 | 0.45 | 60 | none | 8 of 11 | 0.73 | 3.00 |
| 45 | 0.45 | 60 | area | 7 of 11 | 0.64 | 3.00 |
| 45 | 0.45 | 60 | all | 0 of 11 | 0.00 | 12.00 |
| 220 | 0.2 | 6 | none | 0 of 11 | 0.45 | 2.44 |
| 220 | 0.2 | 6 | all | 0 of 11 | 0.03 | 9.09 |
| 45 | 0.45 | 6 | none | 0 of 11 | 0.25 | 7.02 |
| 45 | 0.45 | 6 | all | 0 of 11 | 0.00 | 11.98 |

For k = 220 the condition k ≥ √(3n ln n) ≈ 214 of Theorem 1 (a) holds. For k = 45 the bound of (b) is 0.64 for each stimulus. With short presentations (T = 6) the sets are different from each other, but without normalization they overlap much more. A normalization inside the area alone does not prevent the capture in these runs.

For the bound in Theorem 1 (b), two stimuli were shown without normalization in 40 runs each, with n = 1000, p = 1/2 and T = 60:

| k | β | Second set equal to the first | 1 − (1 − k/n)^k |
|---|---|---|---|
| 20 | 0.6 | 0.40 | 0.33 |
| 32 | 0.5 | 0.82 | 0.65 |
| 50 | 0.4 | 0.95 | 0.92 |

The observed fractions are larger, since a neuron of A can also join after the first step.

Run: `python sim/capacity.py`

## Scope

- T has to be at least a constant times (ln n)/β, which is of order √(k ln n). For shorter presentations neither theorem applies.
- The weights can grow without a bound, and the proof uses weights of more than 2k. If they are capped at a constant, the capture of a set that shares only a few neurons with the first assembly is not covered.
- The stimuli have no neurons in common. The probability p and the constants c_0, δ, B are fixed while n grows.
- Theorem 2 is about the first two stimuli and one normalization between them. A slow fading of the weights, as in [1], is not treated. It does not give the number of assemblies that can be stored with normalization.

## References

[1] C. H. Papadimitriou, S. S. Vempala. Random projection in the brain and computation with assemblies of neurons. ITCS 2019, LIPIcs 124, article 57. doi:10.4230/LIPIcs.ITCS.2019.57

[2] M. Dabagia, C. H. Papadimitriou, S. S. Vempala. Computation with sequences of assemblies in a model of the brain. ALT 2024, PMLR 237. arXiv:2306.03812

[3] C. H. Papadimitriou, S. S. Vempala, D. Mitropolsky, M. Collins, W. Maass. Brain computation by assemblies of neurons. PNAS 117(25), 14464–14472, 2020. doi:10.1073/pnas.2001893117

[4] Assemblies of neurons: a sharp phase transition in the plasticity. [spiking-assembly-support](../spiking-assembly-support/)
