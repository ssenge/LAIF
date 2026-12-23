# Clustering of input patterns with O(k log(t_m/δ) + log(1/Δ)) auxiliary spiking neurons

23 December 2026

In the neural clustering problem of [1], patterns of n input neurons are shown one after the other, and each of k output neurons has to represent one cluster of similar patterns. The network remembers which output belongs to which cluster for t_m rounds, and it releases an output that has not been used for a constant multiple of this time.

| | Previous best bound [1] | Here (Theorem 1) | Status |
|---|---|---|---|
| Auxiliary neurons | O(log³(1/Δ) log(t_m/δ) log(1/δ) / Δ^{3/2}) as stated in Theorem 3; its mapping module alone has Θ̃(r k) by Theorem 14, where r = O(log(1/Δ) log(t_m/δ) / √Δ) | O(k log(t_m/δ) + log(1/Δ)) | Proof.paper |
| Rounds for which a pattern is shown | O(log²(1/Δ) log(t_m/δ) / Δ) | O(log(t_m/δ) · (log(1/Δ) + log log(t_m/δ))) | Proof.paper |
| Closeness α: relative distance to the centre at most Δ/α | α = O(log⁴(1/Δ)) | α = 16 | Proof.paper |
| Numbers of ones in the patterns | all equal, and it is conjectured that this assumption can be removed | arbitrary, with O(log n · log(t_m/δ)) more auxiliary neurons, so not independent of n, and α = 40 (Theorem 5) | Proof.paper |

So the dependence on 1/Δ is logarithmic instead of polynomial, and patterns of the same cluster may differ more. For constant Δ the number of rounds is not better than in [1], since it has the additional factor log log(t_m/δ). The bits of the sketch below are parities of random subsets, a known sketch for Hamming distances [2]. To our knowledge the bounds for spiking networks are new.

The network needs the promise on the input for windows of H = O(t_m) rounds (see below), while Definition 1 in [1] is written with windows of t_m rounds.

## The problem and the model

The model is that of [1]. A neuron u with bias β(u) ≥ 0 has the potential Σ w(v, u) − β(u) over the neurons v that fired in the round before, and it fires with probability 1/(1 + e^{−pot/λ}). Every neuron has only outgoing weights ≥ 0 or only outgoing weights ≤ 0, and inputs have no incoming edges. All neurons except the inputs are off in round 0. Neurons that are neither inputs nor outputs are *auxiliary*, and they are counted.

The relative distance of two patterns X and Y is |X △ Y| / max(|X|, |Y|), where |X| is the number of ones. Up to Theorem 5 all patterns and centres have p ones, as in [1], so this is |X △ Y| / p. Let 0 < Δ ≤ 1. The input is *well-behaved* if every pattern is shown for at least t_p consecutive rounds, and if for every window of H rounds there are centres X_1, ..., X_k with pairwise relative distance at least Δ such that each pattern shown in the window has relative distance at most Δ/α from one of them. Here H = 13 t_m + O(t_p). In [1] the introduction speaks of windows of Θ(t_m) rounds and Definition 1 of windows of t_m rounds. A longer window is needed here, since outputs may be occupied for longer than t_m rounds. The centres may differ from window to window. The input does not depend on the random choices of the network.

For each window of t_m rounds, the following has to hold with probability at least 1 − δ. When a pattern has been shown for t_p rounds, exactly one output fires, and it goes on alone as long as the pattern stays. Close patterns (relative distance at most 2Δ/α, so with the same centre) in the window get the same output, and patterns with different centres get different outputs. An output that has not been used for c t_m rounds is free for other clusters.

**Gates.** We use neurons with integer weights and an integer threshold T ≥ 1 that fire if and only if the weighted sum is at least T. With doubled weights and bias 2T − 1 the potential of such a neuron is an odd integer, and it is positive if and only if the gate has to fire. The theorem is stated for exact gates. With the sigmoid it holds for every single window in the first τ rounds, with 2δ in place of δ, if 1/λ is a large enough multiple of log(τ N/δ), where N is the number of neurons. The number of neurons does not depend on τ. A gate that needs outgoing weights of both signs is replaced by two copies with the same incoming edges.

## Theorem 1

*Let t_m ≥ t_p and 0 < δ < 1/2. There is a network with O(k log(t_m/δ) + log(1/Δ)) auxiliary neurons that solves the clustering problem with α = 16 and t_p = O(log(t_m/δ) · (log(1/Δ) + log log(t_m/δ))). The random choices are made once: which inputs have an edge to which gate of the sketch.*

## Sketches

Let q = min(1/2, 1/(2Δp)). For l = 1, ..., L let S_l be a random set that contains each input independently with probability q. The *sketch* of a pattern X is the vector of the bits x_l = |X ∩ S_l| mod 2.

**Lemma 2.** *Let X and Y be fixed patterns. If their centres are the same, their sketches differ in more than 5L/32 bits with probability at most e^{−L/60}. If their centres are different, they differ in at most 5L/32 bits with probability at most e^{−L/60}.*

*Proof.* Let D = |X △ Y|. Bit l differs if and only if |(X △ Y) ∩ S_l| is odd, which has probability (1 − (1 − 2q)^D)/2, and the bits are independent.
Let Δp ≥ 1, so q = 1/(2Δp). For the same centre, D ≤ 2Δp/16, and the probability is at most qD ≤ 1/16. For different centres, D ≥ Δp − 2Δp/16 = 7Δp/8, and the probability is at least (1 − e^{−2qD})/2 ≥ (1 − e^{−7/8})/2 > 0.29.
Let Δp < 1, so q = 1/2. For the same centre, D < 1, so X = Y. For different centres, D ≥ 7Δp/8 > 0, and the probability is 1/2.
The threshold 5/32 has distance at least 3/32 from both values, and Hoeffding's inequality gives e^{−2L(3/32)²} < e^{−L/60}. ∎

**Lemma 3.** *Let 2^B ≥ 3/Δ + log₂ M. For a fixed X, |X ∩ S_l| ≥ 2^B has probability at most 1/M.*

*Proof.* The size is binomial with mean qp ≤ 1/(2Δ). For a ≥ 2e times the mean, the probability of a value of at least a is at most 2^{−a}. ∎

## The algorithm

Time is divided into *cycles* of C rounds, and a cycle into 2L + 2 slots.

- *Sketch, twice.* In slots 1 to L the bits x_1, ..., x_L are computed from the present input and stored in a register x. In slots L + 1 to 2L they are computed again and compared with the register. If some bit differs, nothing more is done in this cycle.
- *Decision, slot 2L + 1.* Each output j has a bit occ_j and a stored sketch s_j. It *matches* if occ_j is on and x and s_j differ in at most 5L/32 bits. The first matching output is chosen. If there is none, the first output with occ_j off is chosen. The chosen output j is switched on and all others off, and s_j := x, occ_j := 1, fresh_j := 1.
- *Forgetting, slot 2L + 2.* A counter counts the cycles modulo 2^W. When it returns to 0, at the end of an *epoch* of E = 2^W C rounds, for each j: if fresh_j is off, occ_j is switched off, and fresh_j is switched off in any case.

**Lemma 4.** *Let t_p ≥ 2C + O(1). A sketch that takes part in a decision is the sketch of the pattern shown at the beginning or at the end of the two passes.*

*Proof.* At most one change of the pattern falls into the 2L slots. If it is in the first pass, the second pass gives the sketch of the new pattern. If it is in the second pass, the register holds the sketch of the old one. The decision takes place only if both passes agree. This includes the bit in whose computation the pattern changes, since this bit is computed once more in the other pass. ∎

*Proof of Theorem 1.* Choose W as the smallest number with E = 2^W C ≥ t_m + 4C + O(1). Since C = O(t_p) and t_p ≤ t_m, E = O(t_m).

An output that was chosen in a decision keeps occ_j for at least E − C rounds more, since the first end of an epoch only switches fresh_j off. It loses occ_j after at most 2E rounds if it is not chosen again.

Fix a window of t_m rounds, and consider all patterns shown in it or in the 5E + C rounds before. There are at most N₀ = O(t_m/t_p) + 2 of them. By Lemmas 2 and 3 there is a choice L = O(log(t_m/δ)) and B = O(log(1/Δ) + log log(t_m/δ)) such that with probability at least 1 − δ all these sketches are computed correctly and all their pairs are classified correctly by the threshold 5L/32. Assume this, and let H = 6E + t_m + O(t_p), so that all these patterns belong to one set of at most k centres. (E < 2(t_m + 4C + O(1)) gives the bound for H above.)

After the first 2E + C of these rounds, each stored sketch with occ_j on is that of a pattern of the interval, so an output matches a sketch if and only if its stored sketch is from the same cluster. Suppose that after these rounds two outputs j < j' are occupied with sketches of the same cluster. Both were chosen during the last 2E rounds. Then j was chosen last after j', since otherwise the pattern for which j' was last chosen would have matched j first. As long as j is occupied, j' is not chosen again. All outputs have the same ends of epochs, so j' is released no later than j, and at most 2E rounds after it was chosen last. A new pair of this kind never arises, since an unoccupied output is chosen only if none matches. Hence after 4E + C rounds different occupied outputs belong to different clusters. If the present pattern matches no output, the clusters of the occupied outputs are different from its own, so at most k − 1 outputs are occupied, and an output is free.

Now let a pattern be shown for t_p = 2C + O(1) rounds. In this time a whole cycle has begun and has reached its decision, so an output of its cluster was chosen. In all later cycles the pattern matches the same output, and the others stay off. When a pattern of the same cluster is shown again within the window, its last decision was at most t_m + 3C rounds before the next one, so its output is still occupied and is chosen again. Patterns of different clusters in the window get different outputs, since an output changes its cluster only after its release, and this takes at least E − C ≥ t_m + 3C rounds after its last decision.

If the window begins less than 5E + C rounds after the start, the same holds, since all outputs are free at the start. ∎

## The network

A stored bit is a neuron with a self-loop of weight 2 and threshold 2. It is switched on by gates with weight 2 to it, and off by gates with weight −2.

- *Clock.* A gate that sees the first spike of an input starts a ring of D = O(B) neurons, which fire one after the other. One turn is a slot. The slots of a cycle are counted by 2L + 2 stored bits I_1, ..., I_{2L+2}, of which exactly one is on. The cycles are counted by W stored bits. A spike of the last neuron of the ring moves the slot counter on.
- *A bit of the sketch.* A register R with B stored bits is shared by all l. For each l there is one gate g_l with weight 1 from the inputs in S_l, weight |S_l| + 1 from I_l and from I_{L+l}, weight −2^b from bit b of R, and threshold |S_l| + 1. Only the gate of the present slot can fire, and it fires if and only if |X ∩ S_l| ≥ R. The digits of |X ∩ S_l| are found one after the other, from the highest one: a digit of R is switched on, and it is switched off again if no g_l fires. This takes 4 rounds for each digit. At the end the lowest digit of R is x_l.
- *Comparison.* The register x consists of L stored bits, written with two gates for each bit in the first pass. In the second pass one gate for each l reads x_l in its slot, and two gates compare it with the lowest digit of R. They switch on a stored bit `bad`, which blocks the decision and is switched off at the start of each cycle.
- *Decision.* For each j and l two gates test x_l > s_{jl} and x_l < s_{jl}. A gate with weight L + 1 from occ_j, weight −1 from the 2L test gates and threshold L + 1 − ⌊5L/32⌋ tests whether j matches. The first match and the first free output are found with O(1) gates for each j. The register x is copied to s_j by 2L gates.
- *Outputs.* Output j is itself a stored bit. It has only positive outgoing weights, and is switched on and off by the decision.

The number of auxiliary neurons is O(kL) for the stored sketches and the decision, O(L + B) for the sketch and the slots, and W = O(log t_m) for the epochs. In total this is O(k log(t_m/δ) + log(1/Δ)). A cycle has C = O(LB) rounds, and this gives t_p. ∎

## Patterns with different numbers of ones

In [1] it is assumed that all patterns have p ones, with the remark: "We conjecture that this assumption can be easily removed". Here it is removed for the network of this page, at the price of O(log n · log(t_m/δ)) more auxiliary neurons and α = 40. The number of neurons in [1] does not depend on n, so the conjecture is not settled in the form without n.

**Theorem 5.** *Let the patterns and the centres be arbitrary non-empty sets of inputs. Under the other assumptions of Theorem 1 there is a network with O(k log(t_m/δ) + log n · log(t_m/δ) + log(1/Δ)) auxiliary neurons that solves the clustering problem with α = 40 and t_p = O(log(t_m/δ) · (log(1/Δ) + log log(t_m/δ))).*

The *class* of a pattern X is s(X) = ⌊log₂ |X|⌋. For each class i = 0, ..., ⌊log₂ n⌋ + 1 and l = 1, ..., L let S_{i,l} be independent random sets that contain each input independently with probability q_i = min(1/2, 1/(2Δ2^i)). Let x^i be the vector of the bits |X ∩ S_{i,l}| mod 2. The sketch of X consists of x^s and x^{s+1} for its class s = s(X), and of s mod 3.

Two sketches, of X with class s and of Y with class s', are compared as follows. If s ≡ s' mod 3, compare x^s with y^{s'}. If s ≡ s' + 1, compare x^s with y^{s'+1}. If s + 1 ≡ s', compare x^{s+1} with y^{s'}. The sketches match if the two vectors differ in at most 5L/32 bits.

**Lemma 6.** *For fixed patterns X and Y, the comparison gives the wrong answer to the question whether X and Y have the same centre with probability at most e^{−L/60}.*

*Proof.* Let m = max(|X|, |Y|) and D = |X △ Y|. A pattern X and its centre C satisfy |X △ C| ≤ (Δ/40) max(|X|, |C|), so max(|X|, |C|) ≤ (40/39)|X| and |X △ C| ≤ Δ|X|/39.
For the same centre this gives D ≤ 2Δm/39. For different centres C and C', max(|C|, |C'|) ≥ (39/40)m, so D ≥ (39/40)Δm − 2Δm/39 > 0.92 Δm.

*Classes that differ by at most 1.* Then both vectors belong to the same class i = max(s, s'), and 2^i ≤ m < 2^{i+1}. A bit differs with probability (1 − (1 − 2q_i)^D)/2.
Let Δ2^i ≥ 1. For the same centre the probability is at most q_i D ≤ m/(39 · 2^i) < 2/39. For different centres it is at least (1 − e^{−2 q_i D})/2 ≥ (1 − e^{−0.92})/2 > 0.3.
Let Δ2^i < 1. Then q_i = 1/2. For the same centre D < 4/39, so X = Y. For different centres D > 0, and the probability is 1/2.

*Classes that differ by 2 or more.* Then min(|X|, |Y|) < m/2 and D > m/2, so the centres are different. The compared vectors belong to two different classes, whatever s and s' are modulo 3: they would belong to the same class only if s = s', s = s' + 1 or s + 1 = s'. So they are independent. A bit of x^i with i = s or i = s + 1 is 1 with probability (1 − (1 − 2q_i)^{|X|})/2. This is 1/2 if q_i = 1/2, and otherwise 2 q_i |X| ≥ 2^s/(Δ2^{s+1}) ≥ 1/2, so it lies between (1 − e^{−1/2})/2 > 0.19 and 1/2. The same holds for Y. Two independent bits that are 1 with probabilities a, b between 0.19 and 1/2 differ with probability a + b − 2ab ≥ 2 · 0.19 · 0.81 > 0.3.

In all cases the threshold 5/32 has distance at least 3/32 from the probability, and Hoeffding's inequality gives the claim. ∎

*Proof of Theorem 5.* The algorithm is that of Theorem 1 with these sketches. A pass has 2L slots, L for x^s and L for x^{s+1}, and s mod 3 is stored in the first pass and compared in the second one like the bits of the sketch. The mean of |X ∩ S_{i,l}| for i ≥ s(X) is at most 2^{s+1}/(2Δ2^s) = 1/Δ, so Lemma 3 holds with 2^B ≥ 6/Δ + log₂ M. The rest of the proof of Theorem 1 uses only that the sketches are computed correctly and that all pairs are classified correctly.

In the network, for each i a gate tests whether |X| ≥ 2^i, and a gate z_i, with weight 1 from this test and weight −1 from the next one, fires if and only if s(X) = i. Instead of the gates g_l there are gates for each class i, each l and each of the two parts of the sketch. Such a gate has weight 1 from the inputs in S_{i,l}, weight n + 1 from its slot, weight n + 1 from z_i or z_{i−1}, weight −2^b from bit b of R, and threshold 2(n + 1). So only the gate for the present slot and the present class can fire. These are O(L log n) gates. The class modulo 3 is stored in three bits, in the register and for each output. For each output three gates compare the pairs of vectors above, and gates that read the classes modulo 3 enable one of them. This needs O(L) gates for each output.

The gates z_i pass on a change of the pattern two rounds later than the inputs do. Between the last test of a digit in one slot and the first one in the next slot there are more than two rounds, so a change of the pattern affects the computation of at most one bit. The class modulo 3 is written and compared in the first slot of the passes together with the first bit. So one of the two passes gives all bits and the class of the same pattern, and since the decision takes place only if the passes agree in all of them, Lemma 4 holds here too. ∎

If it is known in advance that all numbers of ones lie between p_min and p_max, the classes between them are enough, and log n can be replaced by 1 + log(p_max/p_min).

## Scope

- In Theorem 1, as in [1], all patterns have the same number p of ones. The numbers k, Δ, t_m and δ, and in Theorem 1 also p, are known when the network is built. The input is fixed independently of the random sets S_l.
- An output of the pattern before may go on firing until the new pattern has been shown for t_p rounds.

Not formalized: Theorems 1 and 5.

## Numerical check

`sim/cluster.py <seed> <seconds>` builds the network from threshold gates, checks that no bias is negative and that every neuron has one sign, starts with all neurons off, and tests the conditions of the problem on the outputs in every round after the first 2C + 20 rounds of a pattern. The centres have the smallest relative distance that is allowed (for p = 16 the smallest one that is possible), and more than k clusters occur over time, so that outputs are released and used again.

| n | p | Δ | k | L | Auxiliary neurons | C | Patterns shown | Right |
|---|---|---|---|---|---|---|---|---|
| 700 | 128 | 1/2 | 3 | 64 | 2,028 | 2,860 | 870 | 869 |
| 1,500 | 512 | 1/8 | 4 | 64 | 2,432 | 3,380 | 570 | 567 |
| 300 | 16 | 1/16 | 3 | 40 | 1,315 | 2,132 | 1,140 | 1,140 |

In every run with a wrong pattern the sketches of two patterns were misclassified. This is the error event of Lemma 2, and the values of L here are smaller than the proof needs for a small δ. Without the second pass of the sketch the same test finds wrong patterns. Exact gates are used in place of the sigmoid.

`sim/sizes.py <seed> <seconds>` does the same for the network of Theorem 5. The centres have between 1 and 329 ones, many of them are nested in each other, and many pairs have a relative distance close to Δ.

| n | Δ | k | L | Relative distance to the centre | Auxiliary neurons | C | Patterns shown | Right |
|---|---|---|---|---|---|---|---|---|
| 400 | 1/2 | 3 | 48 | ≤ Δ/40 | 4,166 | 4,268 | 720 | 720 |
| 600 | 1/8 | 3 | 48 | ≤ Δ/40 | 4,279 | 5,820 | 280 | 280 |
| 400 | 1/2 | 3 | 64 | ≤ Δ/16 | 5,478 | 5,676 | 100 | 100 |

For small patterns Δ/40 allows no difference to the centre at all, and the last row therefore uses larger differences than Theorem 5 allows.

## References

1. Y. Hitron, N. Lynch, C. Musco, M. Parter. Random sketching, clustering, and short-term memory in spiking neural networks. ITCS 2020, LIPIcs 151, 23:1-23:31.
2. E. Kushilevitz, R. Ostrovsky, Y. Rabani. Efficient search for approximate nearest neighbor in high dimensional spaces. SIAM Journal on Computing 30(2), 457-474, 2000.
