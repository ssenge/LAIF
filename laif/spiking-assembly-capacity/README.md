# How many assemblies can a brain area store? One, n/k or a constant times (n/k)²

23 December 2026, Theorem 4 added on 24 December 2026

In the assembly model of [1] a brain area with n neurons learns a stimulus: the k neurons with the largest input fire in every step, connections between neurons that fire one after the other become stronger by a factor 1 + β, and after some steps one fixed set of k neurons fires, the *assembly* of the stimulus. How many assemblies a brain area can hold is asked in [1] (Section 6, question 7, in terms of overlaps). In [2] up to n/(2k) assemblies of a sequence are stored, with weights that are normalized after each round, and simulations there store more than n/k. A normalization or a slow fading of the weights (*homeostasis*) is part of the model in [1, 2, 3]. It is noted in [1] that the system is severely limited without it, since it cannot erase information, and in [3] that it interferes only minimally with the phenomena studied there.

So the model without any normalization is not the one that [1, 2, 3] have in mind. This page makes precise what goes wrong in it, and it shows that a normalization of all weights lets the area store the largest possible number of disjoint assemblies, up to a factor 1 + o(1). Without normalization, and if the stimuli are shown long enough, all of them end in the assembly of the first one as soon as k is a little larger than √n. The size k ≈ √n is the one suggested in [1].

| Second and later stimuli, shown for T ≥ C(ln n)/β steps | Previous best bound | Here |
|---|---|---|
| No normalization, √(3n ln n) ≤ k ≤ n^{1−c} | none stated | all stimuli up to number n end in the assembly of the first one, so there is one assembly (Theorem 1) |
| No normalization, any k from n^c to n^{1−c} | none stated | the second stimulus ends in the assembly of the first one with probability at least 1 − (1 − k/n)^k − o(1), which is about 1 − e^{−k²/n} (Theorem 1) |
| All weights that arrive at a neuron are normalized after each stimulus, any k from n^c to n^{1−c} | none stated for separate stimuli | (1 − o(1))n/k stimuli get pairwise disjoint assemblies, and each is recalled exactly by its stimulus or by half of its neurons (Theorem 3) |

The number of stimuli that can be stored thus depends on how long each one is shown. Theorem 4 is about short presentations of 2 to ln n steps, without any normalization:

| Stimuli shown for T steps, 2 ≤ T ≤ ln n, B_0β\* ≤ β ≤ Bβ\* | Previous best bound | Here |
|---|---|---|
| No normalization | about 0.017(n/k)², measured in simulations [5] | n²/(64Tk²) stimuli get different assemblies, and each is recalled exactly by its stimulus or by half of its neurons (Theorem 4) |

In the simulations of [5] the number of assemblies that can be recalled from half of their neurons grows close to (n/k)², and a rule that inhibits neurons that fired before raises the constant to about 0.40. Theorem 4 is a lower bound of this order for the plain model, for constant T and for β above a large constant times β\*. The simulations of [5] and those below use smaller β, which the theorem does not cover.

To our knowledge these statements are new.

## Model

There are n neurons in the area and m stimuli, m ≤ n except in Theorem 4, each with its own k stimulus neurons. Every edge from a stimulus neuron to a neuron of the area and every directed edge between two different neurons of the area is present with probability p, independently. All weights are 1 at the start.

The stimuli are shown one after the other, each for T steps. When stimulus a is shown, its neurons fire at the times 0, 1, ..., T − 1, and no other neuron fires at time 0. At time t + 1 the set A_{t+1}^{(a)} of the k neurons of the area with the largest input fires, where the input of j is the sum of the weights of its edges from the stimulus neurons and from A_t^{(a)} (for t ≥ 1). Ties are broken by a uniformly random order of the neurons that is drawn anew in every step, independently of everything else. If i fires at time t and j at time t + 1, the weight of an edge from i to j is multiplied by 1 + β after that. The weights are kept for the next stimulus. We write A^{(a)} = A_T^{(a)} for the final set.

**Assumptions.** Let 0 < c_0 < 1/2, 0 < p ≤ 1/2, δ > 0 and B > 1 be constants, n^{c_0} ≤ k ≤ n^{1−c_0}, and (1 + δ)β\* ≤ β ≤ Bβ\* with

 β\* = (√2 − 1) · √( 2(1 − p) ln(n/k) / (pk) ).

This is the range in which a single stimulus leads to one fixed set, by Theorem 1 of [4]. (There a fixed order is used for ties. The proof holds for every order that does not depend on the edges, also for a new one in each step.) "Whp" means with probability 1 − o(1) as n → ∞. Note that β goes to 0 like √((ln n)/k), so β ln n → 0.

**Theorem 1.** *There is a constant C such that the following holds for T ≥ C(ln n)/β, without normalization.*
*(a) If k ≥ √(3n ln n), then whp A_t^{(a)} = A^{(1)} for all stimuli a = 2, ..., m and all t with 4 ≤ t ≤ T.*
*(b) In general, A^{(2)} = A^{(1)} with probability at least 1 − (1 − k/n)^k − o(1).*

**Theorem 2.** *There is a constant C such that the following holds for T ≥ C(ln n)/β. After the first stimulus let all weights of the edges that arrive at a neuron of the area, from all stimuli and from the area, be multiplied by a common factor for this neuron such that their sum is what it was at the start. Then whp no neuron of A^{(1)} fires while the second stimulus is shown.*

**Theorem 3.** *There are constants C, c > 0 such that the following holds for T ≥ C(ln n)/β and m = ⌊(1 − n^{−c})n/k⌋ stimuli, if after each stimulus all weights of the edges that arrive at a neuron are normalized as in Theorem 2. Whp for every stimulus a the set A_t^{(a)} is the same for all t with ln n ≤ t ≤ T, and the final sets A^{(1)}, ..., A^{(m)} are pairwise disjoint. After all m stimuli each of them can be recalled exactly, while the weights are kept fixed:*
*(a) if only the neurons of stimulus a fire, the k neurons with the largest input are A^{(a)};*
*(b) if any set of at least k/2 neurons of A^{(a)} fires, without a stimulus, then A^{(a)} fires two steps later, and in all steps after that.*

There are at most n/k pairwise disjoint sets of k neurons. So the number of stimuli in Theorem 3 is optimal up to a factor 1 + o(1), if the sets are to be disjoint.

**Theorem 4.** *For every c_0 ∈ (0, 1) there are constants B_0 and C, which depend on c_0 only, such that the following holds for every constant B ≥ B_0, if k ≤ n^{1−c_0}, 0 < p ≤ 1/2, pk ≥ (ln n)^5, B_0β\* ≤ β ≤ Bβ\* and 2 ≤ T ≤ ln n. Let m ≤ n²/(64Tk²) stimuli with new random edges be shown one after the other, each for T steps, without any normalization. Here p may depend on n, and m may be larger than n. Then whp*

- *every stimulus a has one set A^{(a)} that fires in all of its T steps, and |A^{(a)} ∩ A^{(b)}| ≤ 2k²/n + C ln n for all a ≠ b;*
- *after all m stimuli, with the weights kept fixed, stimulus a alone makes A^{(a)} fire in every step;*
- *if H_a ⊂ A^{(a)} has at least k/2 elements and is, given A^{(a)}, chosen independently of the edges in the area and of the other stimuli, for example at random, then the firing of H_a makes exactly A^{(a)} fire in the next step and in all later steps, for all a at once.*

For constant T these are of the order (n/k)² assemblies, far more than the n/k disjoint ones.

Status: Proof.paper, with simulations. Not formalized in Lean.

## Idea

While a stimulus is shown for a long time, the edges inside its assembly A become stronger in every step, up to weights that are larger than any sum of ordinary weights. A new stimulus first selects a random set of k neurons. If this set contains a single neuron i of A, the strong edges from i bring about pk neurons of A to fire in the next step, and these bring all others. A random set of k neurons meets A with probability about 1 − e^{−k²/n}. A normalization of all weights after the first stimulus makes the neurons of A deaf to the second one, because their weight is concentrated on the edges from the old stimulus and from A.

## Three facts for Theorems 1 and 2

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

## Proof of Theorem 3

**Notation.** Let L = ⌈ln n⌉. Before stimulus a let V_a be the set of neurons that are in no final set yet, n_a = |V_a|, r_a = n_a/k, λ_a = √(2 ln r_a) and s = √(p(1 − p)k). Then n_a ≥ n − mk ≥ n^{1−c} and r_a ≥ n^{c_0−c}. Since ln r_a ≤ ln(n/k), we have βpk ≥ (√2 − 1)(1 + δ)λ_as, and βpk is at most a constant times λ_as. A neuron of V_a that fired before is called *used*, and D_a is the set of the used neurons of V_a. A neuron of V_a \ D_a is *new*. All constants c, c', c'', ... are positive. They are chosen in this order: first ε ≤ 1/8 with 4ε < g/2 for g = (√2 − 1)δ, and an exponent c_2 with 2c_2 < ε²; then c' = c_0c_2/8; then c_5 < min(c'/4, c_0/4); then ε_2, small compared with c_5; and last the constant c of the theorem, small compared with all others.

*What is known about the edges.* During the process we look at the edges out of a neuron only after it has fired. There is one more source of information: the common factor of a neuron j depends on S_j, the number of all edges that arrive at j. For a neuron that never fired the factor is 1. We therefore reveal all numbers S_j at the start. Given these numbers and the history, the edges to different neurons j are still independent, and for each j the edges that have not been looked at form a uniformly random subset, of a known size, of the R possible edges from neurons that never fired and from stimuli that were not shown. Here R ≥ n^{1−c}/2. Let p_j be the density of this subset.

*Claim.* Whp |p_j − p| ≤ n^{c_5}/√R for all j and at all times, as long as j satisfies (H2) below. Indeed, for a fixed list of the stimuli and times at which j fires, all sets are determined by the randomness other than the edges to j, except for the effect of S_j, which acts only through the firing of j. So the set of the possible edges is fixed, and Chernoff's inequality gives the bound with probability at least 1 − 2e^{−cn^{2c_5}}. By (H2) there are at most e^{Cn^{c_5}ln n} lists.

So the number of edges from k given new sources to j has a hypergeometric distribution whose mean differs from pk by at most kn^{c_5}/√R ≤ λ_as n^{−c''}, since k ≤ n^{1−c_0}, c_5 < c_0/4 and c is small. The Chernoff bounds of the binomial distribution with parameters k and p_j hold for it, by Hoeffding's comparison of the exponential moments, and the lower bounds for its tails have the same exponents as before, since k/R → 0. If two such numbers for the same j come from disjoint sets of sources, the value of one shifts the mean of the other by a factor 1 + O(k/R) only, which is covered by the same error. Below we speak of independent binomial numbers with parameter p and mean this, with an error of λ_as n^{−c''} in the mean. We also use Lemma 1 of [4], for a finite number of constants ε and with λ_a in place of λ, which changes its constants only. It holds whp for all sets O of at most c_1k neurons at once: all but C|O|(|O|/k + (ln n)/√(pk)) neurons j satisfy |e(O, j) − p|O|| ≤ ελ_as, where e(O, j) is the number of edges from O to j. The other j are called *exceptional* for O.

**Induction hypothesis before stimulus a.**
- (H1) The final sets A^{(b)}, b < a, are disjoint. For j ∈ A^{(b)} all weights of edges from all other stimuli and from neurons outside of A^{(b)} are at most n^{−3}.
- (H2) Every neuron of V_a fired in at most n^{c_5} of the earlier stimuli, and for each of these at most L times. For each b < a at most kn^{−4c'} neurons fired that are not in A^{(b)}.

By (H2) |D_a| ≤ mkn^{−4c'} ≤ n^{1−4c'}. Also r_a ≥ n^{c_0/2}, so r_a^{−2c_2} ≤ n^{−8c'}.

*Consequences for the weights.* By (H1) no neuron of an earlier final set fires during stimulus a, as in the proof of Theorem 2: the inputs of these neurons are at most 2k(1 + o(1))n^{−3}, and more than k neurons of V_a have an input of at least 1/2. For j ∈ V_a the weight of an edge at the start of stimulus a is c_j(1 + β)^{f}, where f ≤ Ln^{c_5} is the number of times at which both ends fired one after the other, and c_j ≤ 1 is the product of the normalization factors. The boosts of the edges to j add at most 2kLn^{c_5} · 2β to the sum of the weights, which is at least pn/2. So 1 − c_j ≤ Cβkn^{c_5}L/n. Therefore the input of j at any time of stimulus a differs from the one with the old boosts and factors removed by at most

 2k(1 − c_j) + 4βLn^{c_5}|A_t ∩ D_a| ≤ λ_as n^{−c''}, if |A_t ∩ D_a| ≤ kn^{−c'}. (1)

Here we use βk = O(λ_as), k ≤ n^{1−c_0}, c_5 < c'/4 and c_5 < c_0/2. Edges from earlier stimuli do not matter, since these are silent.

**One stimulus.** We follow the proof of Theorem 1 of [4] with V_a in place of the whole area. Let X_j be the number of edges from stimulus a to j ∈ V_a and x_j = (X_j − pk)/(λ_as). We assume Lemma 1 of [4] and the other statements about the whole graph once for all stimuli. The probabilities of all further statements below are at least 1 − e^{−n^{c''}} for each stimulus, so that the sum over all stimuli is harmless.

- *Time 1.* A_1 consists of the k neurons with the largest c_jX_j. By (1) and Chernoff's inequality all of them have x_j ≥ 1 − ε. There is a θ such that at least k neurons j ∈ V_a have X_j ≥ θ and at most 2k have X_j ≥ θ − 2λ_as n^{−c''}, because a change of the bound by this amount changes the tail probability by a factor 1 + o(1). So all neurons of A_1 have X_j ≥ θ − 2λ_as n^{−c''}. The numbers X_j are new. So |A_1 ∩ D_a| ≤ 4k|D_a|/n_a + n^{c''} ≤ kn^{−3c'} for small c. The set A_1 \ D_a consists of new neurons, so the numbers Y_j of the edges from it to all neurons j are independent binomial numbers in the sense above, independent of the X_j.
- *Time 2.* By Lemma 1 of [4] all but C|O|(|O|/k + (ln n)/√(pk)) ≤ kn^{−5c'} neurons j are not exceptional for O = A_1 ∩ D_a, since √(pk) is larger than n^{3c'}. For the others the input at time 2 is X_j + Y_j + p|A_1 ∩ D_a| with an error of at most ελ_as + o(λ_as), and with βX_j added for j ∈ A_1. As in [4], and now with Chernoff's inequality for independent events, all but kr_a^{−2c_2} ≤ kn^{−8c'} of these j ∈ A_1 have an input of at least 2pk + (√2 + g/2)λ_as, where g = (√2 − 1)δ, and at most kr_a^{−2c_2} neurons outside of A_1 have an input of more than 2pk + (√2 + g/4)λ_as. So |A_2 \ A_1| ≤ 4kn^{−5c'}.
- *Later times.* The comparison of the inputs at the times t and t + 1 in [4] uses Lemma 1 for the sets A_t \ A_{t−1} and A_{t−1} \ A_t and the boosts of this stimulus. The old boosts and factors change each input by o(λ_as) by (1), since |A_t ∩ D_a| ≤ |A_1 ∩ D_a| + 8kn^{−5c'} ≤ kn^{−c'}. So (3) of [4] holds, the numbers of new members decrease at least by the factor 1/ln n in each step, and the set is constant from some time t ≤ L on. In all, at most 16kn^{−5c'} ≤ kn^{−4c'} neurons fire that are not in the final set, and each of them at most L times.

This gives the statement on the constant sets and the second part of (H2) for a.

**(H1) for a + 1.** The new final set is a subset of V_a. Each j ∈ A^{(a)} fired at the times L, ..., T. So the edges from stimulus a to j have a weight of at least (1 + β)^{T−L}/2 before the normalization, and there is at least one. The sum of the weights at the start is at most n + mk ≤ 2n. So the common factor is at most 4n(1 + β)^{−(T−L)}, and all edges from the other stimuli and from neurons outside of A^{(a)}, whose weights were at most 2, have weights of at most n^{−3} for T ≥ C(ln n)/β. The neurons of A^{(b)}, b < a, did not fire. So their weights stay as they are.

**(H2) for a + 1: no neuron is used too often.** Fix a neuron j. We follow j until it is in a final set. Let 𝓗 be the history before stimulus a, together with all edges to j from neurons that fired before. We bound the probability that j fires during stimulus a. Consider the process in which j is never allowed to fire during stimulus a. It agrees with the true one until j fires for the first time, and its sets A_t do not depend on X_j and on the edges to j that are not in 𝓗.

- If j fires at time 1, then x_j ≥ 1 − ε_2.
- Let j fire at time t + 1 ≥ 2 for the first time during stimulus a. Its input is at least 2pk + (√2 − ε_2)λ_as, because at least 3k neurons of V_a have such an input: at time 2 the expected number of neurons i with X_i + Y_i + p|A_1 ∩ D_a| ≥ 2pk + (√2 − ε_2/2)λ_as is at least kr_a^{ε_2/2} for small ε_2, and at later times A_t differs from A_1 by at most 8kn^{−5c'} neurons, so by Lemma 1 for A_1 \ A_t, A_t \ A_1 and A_1 ∩ D_a (with a constant below ε_2/10) the input of all but o(k) of them changes by at most ε_2λ_as/2. This input is X_j + e(A_t \ D_a, j) + e(A_t ∩ D_a, j), up to an error of o(λ_as) by (1). The neurons of A_t \ D_a did not fire before stimulus a, so the edges from them to j are not in 𝓗. If |e(A_t ∩ D_a, j) − p|A_t ∩ D_a|| ≤ ε_2λ_as, then X_j + e(A_t \ D_a, j) is a binomial number that has to exceed its mean by (√2 − 3ε_2)λ_as.

In both cases the probability is at most r_a^{−1+Cε_2}, and there are at most L times t. After time L the set is constant. (The estimates for one stimulus hold for the process without j in the same way.) So, if Lemma 1 holds and outside of an event of probability e^{−n^{c''}} for the other statements, j fires for stimulus a with probability at most Lr_a^{−1+Cε_2} given 𝓗, as long as the condition on A_t ∩ D_a holds. The sum over all a ≤ m is at most (n/k) · L · (n^{1−c}/k)^{−1+Cε_2} ≤ n^{c_5/2}, if ε_2 and c are small compared with c_5. So by Chernoff's inequality, for indicators that are dominated by independent ones, j fires for at most n^{c_5} stimuli with probability at least 1 − e^{−n^{c''}}.

*The condition on O = A_t ∩ D_a.* Here the edges from O to j may be known. We use another argument. Call the list of all pairs (stimulus, time) at which j fires the *pattern* of j. For a fixed pattern all sets A_t^{(b)} \ {j} are determined by the randomness other than the edges to j, since these edges act only through the firing of j. So for a fixed pattern O is a fixed set, and by Bernstein's inequality |e(O, j) − p|O|| > ε_2λ_as has probability at most exp(−n^{c'/2}), since |O| ≤ kn^{−c'}. There are at most (m2^L)^{n^{c_5}} patterns with at most n^{c_5} stimuli and firing times up to L, and at most n^2 choices of the stimulus and the time. As c_5 < c'/4, the sum of all these probabilities is still at most e^{−n^{c'/3}}. ∎

**Recall.** The weights are not changed during the recall. After all m stimuli let j ∈ A^{(a)}. All edges from stimulus a to j were made stronger each time j fired, so they have a common weight W_j, and every other edge to j has a weight of at most (1 + β)^{Ln^{c_5}}W_j = (1 + o(1))W_j. The edges from A^{(a)} to j were made stronger at least T − L − 1 times, so their weights are at least (1 + β)^{−L−1}W_j ≥ W_j/2. By (H1) the other edges have a sum of at most 1/n. The sum of all weights is at least pn/2 and there are at most 2k edges from stimulus a and from A^{(a)}. So W_j ≥ pn/(5k).

(a) By Chernoff's inequality at least pk/2 edges from stimulus a arrive at j. So its input is at least p²n/10. A neuron in no final set has weights of at most 2, so its input is at most 2k = o(n). A neuron of another final set has an input of at most kn^{−3}. So the k neurons with the largest input are those of A^{(a)}.

(b) Let H ⊂ A^{(a)} fire, |H| ≥ k/2. For all sets H of at least k/2 neurons at once, all but C(ln n)/p neurons j have at least p|H|/2 edges from H, by Chernoff's inequality and a union bound as in (F3). For these j ∈ A^{(a)} the input is at least (pk/4) · pn/(10k) = p²n/40, and all neurons outside of A^{(a)} have an input of at most 2k. So in the next step all but C(ln n)/p of the neurons of A^{(a)} fire. By (F2), which holds for A^{(a)} in the same way since most neurons of A_1^{(a)} were new, each j ∈ A^{(a)} has at least pk/3 edges from A^{(a)}, so at least pk/4 from those that fire. The input of such a j is therefore at least (pk/4) · pn/(10k) = p²n/40 again. The input of a neuron outside of A^{(a)} is at most 2k plus the part from the at most C(ln n)/p neurons outside of A^{(a)} that have fired. No weight is larger than Cn/k: for a neuron j of a final set the sum of all weights is at most 2n and at least pk/2 edges have the weight W_j, and for the other neurons all weights are at most 2. So this part is at most C(n/k) ln n = o(n). So all of A^{(a)} fires after two steps, and then in all later steps. ∎

## Proof of Theorem 4

**Notation.** r = n/k ≥ n^{c_0}, λ = √(2 ln r), s = √(p(1 − p)k), and β = bλs/(pk), so b = (√2 − 1)β/β\*. Let M = mk²/n², so TM ≤ 1/64. We have β ≤ C√(ln n)/√(pk) ≤ C(ln n)^{−2}. Let e(O, j) be the number of edges from the set O to j. "Whp" for a statement about one stimulus and one neuron means a probability of at least 1 − n^{−10}, so that the statement holds for all of the at most n² stimuli and n neurons at once.

**The sets.** Let A^{(a)} be the first set that fires for stimulus a. It consists of the k neurons with the most edges from the stimulus, with random order of ties. These edges are new. So A^{(1)}, ..., A^{(m)} are independent uniformly random k-sets, and they are independent of all edges in the area. The bound for |A^{(a)} ∩ A^{(b)}| is the Chernoff bound for a hypergeometric number with mean k²/n. We show that A^{(a)} fires in all steps of stimulus a.

**Three bounds.** Let c_{ij}^{a} be the number of stimuli b ≠ a with i, j ∈ A^{(b)}, for i ≠ j. Let H ⊂ A^{(a)} be A^{(a)} or H_a, and h = |H|. Whp for all a and j:

1. |e(H, j) − ph| ≤ C_1λs, with C_1 depending on c_0 only. This is Chernoff's bound, since H is independent of the edges in the area, λ² ≥ 2c_0 ln n and λ/s → 0. The missing edge from j to itself changes the mean by at most p, which we include in C_1λs.
2. c_{ij}^{a} ≤ K(ln n)/ln ln n for all i ≠ j, with an absolute constant K. It is a binomial number with parameters at most m and (k/n)², so its mean is at most M ≤ 1, and it is at least u with probability at most (e/u)^u.
3. Q(H, j) := Σ_{i ∈ H, i → j} c_{ij}^{a} ≤ 4phM + o(ph) + C(ln n)². To see this, fix H, which is independent of the sets A^{(b)} with b ≠ a and of the edges in the area. Let J be the set of the stimuli b ≠ a with j ∈ A^{(b)}. Whp L_j = |J| ≤ 2mk/n + C ln n. Given J, the sets A^{(b)} \ {j} with b ∈ J are independent uniformly random sets of k − 1 other neurons. So S = Σ_{i ∈ H, i ≠ j} c_{ij}^{a} = Σ_{b ∈ J} |A^{(b)} ∩ H \ {j}| is a sum of negatively associated bits with a mean of at most hL_jk/(n − 1) ≤ (2 + o(1))hM + O(h(ln n)/r), and by Chernoff's bound whp S ≤ (3/2)E S + C ln n. The edges are independent of all these sets, each summand of Q(H, j) is at most C ln n, and the mean of Q(H, j) given the sets is pS. So by Bernstein's inequality whp Q(H, j) ≤ (5/4)pS + C(ln n)², and (5/4)(3/2)·2 < 4.

**Old boosts are small.** If all earlier stimuli kept their first sets, the edge from i to j was strengthened at most Tc_{ij}^{a} times by stimuli other than a. Since βTc_{ij}^{a} ≤ CK/ln ln n → 0, its weight without the effect of stimulus a is at most 1 + 2βTc_{ij}^{a}. So the edges from H to j have, without the effect of stimulus a, a sum of weights between e(H, j) and e(H, j) + P(H, j), where

 P(H, j) ≤ 2βT Q(H, j) ≤ βph(8TM + o(1)) ≤ βph/4, (5)

since T ≤ ln n, T(ln n)/r → 0 and T(ln n)²/(ph) → 0.

**A stimulus keeps its first set.** We use induction on a and on the step t. Let A = A^{(a)} fire in the steps 1, ..., t. For j ∈ A the edges from the stimulus have been strengthened t ≥ 1 times, so the input in step t + 1 is at least (1 + β)X_j + e(A, j) ≥ X_j + βpk + pk − C_1λs. Here X_j ≥ pk for j ∈ A, because whp more than k neurons have at least pk edges from the stimulus. For j' ∉ A no edge was strengthened by stimulus a, so the input is at most X_{j'} + pk + C_1λs + βpk/4. Since X_{j'} ≤ X_j, the first one is larger if (3/4)βpk = (3/4)bλs > 2C_1λs, so if b > 3C_1. This holds for B_0 large enough. So A fires in step t + 1.

**Recall by the stimulus.** After all stimuli the edges from stimulus a to A^{(a)} have the weight (1 + β)^T, and all others the weight 1. So A^{(a)} fires in the first step. In the later steps the inputs are compared as before, now with (1 + β)^T ≥ 1 + β, and with (5) for all stimuli b ≠ a.

**Completion.** Let H = H_a, so h ≥ k/2. The edges between neurons of A^{(a)} were strengthened T − 1 ≥ 1 times by stimulus a. So a neuron of A^{(a)} has an input of at least (1 + β)(ph − C_1λs) ≥ ph + βph − 2C_1λs. A neuron outside has an input of at most ph + C_1λs + βph/4. The first one is larger if (3/4)βph ≥ (3/8)bλs > 3C_1λs, so if b > 8C_1. Then A^{(a)} fires. The same comparison with H = A^{(a)} shows that it fires in all later steps. ∎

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

With the normalization of all weights, stimuli were shown up to three times the number n/k (p = 1/2, T = 60, one run each):

| n | k | β | Stimuli | Largest overlap of two sets | Neurons in no set | Recall by the stimulus | Completion from half |
|---|---|---|---|---|---|---|---|
| 1500 | 75 | 0.3 | 20 = n/k | 0 | 0 | 1.00 | 1.00 |
| 1500 | 30 | 0.5 | 50 = n/k | 0 | 0 | 1.00 | 1.00 |
| 1500 | 75 | 0.3 | 60 = 3n/k | k | 0 | 1.00 | 1.00 |
| 1500 | 30 | 0.5 | 150 = 3n/k | 0.67k | 0 | 0.80 | 0.99 |

The weights are kept fixed during the recall. In both cases the first n/k final sets divide the area completely, each neuron is in exactly one of them. The same happened in 13 of 13 further runs with n/k stimuli, for (n, k) = (600, 30), (1000, 50), (1000, 20) and (1200, 200). After that every new stimulus has to use neurons that already belong to an assembly, and some new sets are equal to old ones.

Short presentations without normalization (k = 60, p = 1/2, β = 0.15, T = 5, one run for each n). The number m of stimuli was doubled from n/k up to 16n/k. The table shows the last m at which every one of up to 60 sampled stimuli brings back at least 0.97 of its set, and the next one:

| n | Last m that holds | mk²/n² | Largest overlap | Completion from a random half, mean | Recall by the stimulus at 2m, mean |
|---|---|---|---|---|---|
| 2000 | 33 = n/k | 0.030 | 0.22k | 0.76 | 0.44 |
| 4000 | 133 = 2n/k | 0.030 | 0.13k | 0.87 | 0.47 |
| 8000 | 533 = 4n/k | 0.030 | 0.12k | 0.88 | 0.47 |
| 12000 | 1600 = 8n/k | 0.040 | 0.12k | 0.81 | 0.49 |

So the number that holds grows like (n/k)², in accordance with [5]. Beyond it a few neurons are in most of the sets. Here β is close to β\*, below the range of Theorem 4, and the completion is only partial.

Run: `python sim/capacity.py`, `python sim/normalized.py` and `python sim/short.py`

## Scope

- In Theorem 4 the plasticity β is at least B_0β\*, with a constant B_0 that is not optimized. The proof gives a large value, and the theorem is asymptotic: for n up to 8000 and k = 60 the sets often still change and the completion from half is often poor at m = n²/(64Tk²). Then the first set that fires for a stimulus is already its assembly. The constant 1/64 is not optimized either, and no upper bound of the order (n/k)² is proved. The half H_a must not be chosen with knowledge of the edges in the area.
- T has to be at least a constant times (ln n)/β, which is of order √(k ln n). This is about Theorems 1 to 3. Theorem 4 is about T ≤ ln n, and the range between is not covered.
- The weights can grow without a bound. The proof of Theorem 1 uses weights of more than 2k, and in Theorem 3 the strong weights are of order n/k. If the weights are capped at a constant, the theorems do not apply.
- The stimuli have no neurons in common. The probability p and the constants c_0, δ, B are fixed while n grows.
- Theorem 3 is about disjoint assemblies and long presentations. How many assemblies can be stored if they may overlap is not answered. In [2] simulations go beyond n/k. A slow fading of the weights, as in [1], is not treated.
- The result of [2] is about sequences, in which one assembly brings about the next one, and short presentations. So it is not directly comparable with Theorem 3.

## References

[1] C. H. Papadimitriou, S. S. Vempala. Random projection in the brain and computation with assemblies of neurons. ITCS 2019, LIPIcs 124, article 57. doi:10.4230/LIPIcs.ITCS.2019.57

[2] M. Dabagia, C. H. Papadimitriou, S. S. Vempala. Computation with sequences of assemblies in a model of the brain. ALT 2024, PMLR 237. arXiv:2306.03812

[3] C. H. Papadimitriou, S. S. Vempala, D. Mitropolsky, M. Collins, W. Maass. Brain computation by assemblies of neurons. PNAS 117(25), 14464–14472, 2020. doi:10.1073/pnas.2001893117

[4] Assemblies of neurons: a sharp phase transition in the plasticity. [spiking-assembly-support](../spiking-assembly-support/)

[5] Assemblies: code for NEMO and the assembly calculus. Software repository, https://github.com/Caerii/assemblies, README, section "A refracted area is an associative memory with a capacity law", read in December 2026.
