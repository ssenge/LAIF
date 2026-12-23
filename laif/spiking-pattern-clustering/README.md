# Clustering of input patterns with spiking neurons: upper bounds, and a lower bound that depends on n

23 December 2026

Paper: [paper/main.pdf](paper/main.pdf) (LaTeX source in `paper/`).

In the neural clustering problem of [1], patterns of n input neurons are shown one after the other, and each of k output neurons has to represent one cluster of similar patterns. The network remembers which output belongs to which cluster for t_m rounds, and it releases an output that has not been used for a constant multiple of this time.

| | Previous best bound [1] | Here (Theorem 1) | Status |
|---|---|---|---|
| Auxiliary neurons | O(log³(1/Δ) log(t_m/δ) log(1/δ) / Δ^{3/2}) as stated in Theorem 3; its mapping module alone has Θ̃(r k) by Theorem 14, where r = O(log(1/Δ) log(t_m/δ) / √Δ) | O(k log(t_m/δ) + log(1/Δ)) | Proof.paper |
| Rounds for which a pattern is shown | O(log²(1/Δ) log(t_m/δ) / Δ) | O(log(t_m/δ) · log(2/Δ)) | Proof.paper |
| Closeness α: relative distance to the centre at most Δ/α | α = O(log⁴(1/Δ)) | α = 16 | Proof.paper |
| Numbers of ones in the patterns | all equal, and it is conjectured that this assumption can be removed | arbitrary, with O(log n · log(t_m/δ)) more auxiliary neurons, so not independent of n, and α = 40 (Theorem 5); or with O(√(log n · log(t_m/δ) · log(2/Δ)) + log²(2/Δ)) more, α = 80 and O(log(t_m/δ) · log²(2/Δ)) rounds (Theorem 10) | Proof.paper |
| Lower bound for arbitrary numbers of ones, N neurons that are not inputs | none stated | N² log N + N log(2t_p) = Ω(log n), so the neurons and the rounds cannot both be independent of n (Theorem 7, for k ≥ 2, Δ ≤ 3/4, δ ≤ 1/4, t_m ≥ 2t_p) | Proof.paper; for fixed weights also in Lean |

So the dependence on 1/Δ is logarithmic instead of polynomial, and patterns of the same cluster may differ more. For constant Δ the number of rounds has the same order as in [1]. The bits of the sketch below are parities of random subsets, a known sketch for Hamming distances [2]. To our knowledge the bounds for spiking networks are new.

The network needs the promise on the input for windows of H = O(t_m) rounds (see below), while Definition 1 in [1] is written with windows of t_m rounds.

## The problem and the model

The model is that of [1]. A neuron u with bias β(u) ≥ 0 has the potential Σ w(v, u) − β(u) over the neurons v that fired in the round before, and it fires with probability 1/(1 + e^{−pot/λ}). Every neuron has only outgoing weights ≥ 0 or only outgoing weights ≤ 0, and inputs have no incoming edges. All neurons except the inputs are off in round 0. Neurons that are neither inputs nor outputs are *auxiliary*, and they are counted.

The relative distance of two patterns X and Y is |X △ Y| / max(|X|, |Y|), where |X| is the number of ones. Up to Theorem 5 all patterns and centres have p ones, as in [1], so this is |X △ Y| / p. Let 0 < Δ ≤ 1. The input is *well-behaved* if every pattern is shown for at least t_p consecutive rounds, and if for every window of H rounds there are centres X_1, ..., X_k with pairwise relative distance at least Δ such that each pattern shown in the window has relative distance at most Δ/α from one of them. Here H = 13 t_m + O(t_p). In [1] the introduction speaks of windows of Θ(t_m) rounds and Definition 1 of windows of t_m rounds. A longer window is needed here, since outputs may be occupied for longer than t_m rounds. The centres may differ from window to window. The input does not depend on the random choices of the network.

For each window of t_m rounds, the following has to hold with probability at least 1 − δ. When a pattern has been shown for t_p rounds, exactly one output fires, and it goes on alone as long as the pattern stays. Patterns with the same centre in the window get the same output, and patterns with different centres get different outputs. An output that has not been used for c t_m rounds is free for other clusters.

**Gates.** We use neurons with integer weights and an integer threshold T ≥ 1 that fire if and only if the weighted sum is at least T. With doubled weights and bias 2T − 1 the potential of such a neuron is an odd integer, and it is positive if and only if the gate has to fire. The theorem is stated for exact gates. With the sigmoid it holds for every single window in the first τ rounds, with 2δ in place of δ, if 1/λ is a large enough multiple of log(τ N/δ), where N is the number of neurons. The number of neurons does not depend on τ. A gate that needs outgoing weights of both signs is replaced by two copies with the same incoming edges.

## Theorem 1

*Let t_m ≥ t_p and 0 < δ < 1/2. There is a network with O(k log(t_m/δ) + log(1/Δ)) auxiliary neurons that solves the clustering problem with α = 16 and t_p = O(log(t_m/δ) · log(2/Δ)). The random choices are made once: which inputs have an edge to which gate of the sketch.*

## Sketches

Let q = min(1/2, 1/(2Δp)). For l = 1, ..., L let S_l be a random set that contains each input independently with probability q. Let B be the smallest integer with 2^B ≥ 16/Δ. The *sketch* of a pattern X is the vector of the bits x_l = min(|X ∩ S_l|, 2^B − 1) mod 2.

**Lemma 2.** *Let X and Y be fixed patterns. If their centres are the same, their sketches differ in more than 5L/32 bits with probability at most e^{−L/60}. If their centres are different, they differ in at most 5L/32 bits with probability at most e^{−L/60}.*

*Proof.* The bits are independent. First consider the parities |X ∩ S_l| mod 2, without the cap 2^B − 1. Let D = |X △ Y|. The parities of X and Y differ if and only if |(X △ Y) ∩ S_l| is odd, which has probability (1 − (1 − 2q)^D)/2.
Let Δp ≥ 1, so q = 1/(2Δp). For the same centre, D ≤ 2Δp/16, and the probability is at most qD ≤ 1/16. For different centres, D ≥ Δp − 2Δp/16 = 7Δp/8, and the probability is at least (1 − e^{−2qD})/2 ≥ (1 − e^{−7/8})/2 > 0.29.
Let Δp < 1, so q = 1/2. For the same centre, D < 1, so X = Y. For different centres, D ≥ 7Δp/8 > 0, and the probability is 1/2.
By Lemma 3 below, the cap changes the bit of X or of Y with probability at most 2 · 2^{−16}. So a bit differs with probability at most 1/16 + 2^{−15} for the same centre, and at least 0.28 for different centres. The threshold 5/32 has distance at least 3/32 − 2^{−15} from both values, and Hoeffding's inequality gives e^{−2L(3/32 − 2^{−15})²} < e^{−L/60}. ∎

**Lemma 3.** *Let the mean of |X ∩ S_l| be at most 1/Δ. Then |X ∩ S_l| ≥ 2^B has probability at most 2^{−16}.*

*Proof.* The size is binomial. For a ≥ 2e times the mean, the probability of a value of at least a is at most 2^{−a}. Here 2^B ≥ 16/Δ ≥ 2e/Δ, and 2^B ≥ 16. In Lemma 2 the mean is qp ≤ 1/(2Δ). ∎

## The algorithm

Time is divided into *cycles* of C rounds, and a cycle into 2L + 2 slots.

- *Sketch, twice.* In slots 1 to L the bits x_1, ..., x_L are computed from the present input and stored in a register x. In slots L + 1 to 2L they are computed again and compared with the register. If some bit differs, nothing more is done in this cycle.
- *Decision, slot 2L + 1.* Each output j has a bit occ_j and a stored sketch s_j. It *matches* if occ_j is on and x and s_j differ in at most 5L/32 bits. The first matching output is chosen. If there is none, the first output with occ_j off is chosen. The chosen output j is switched on and all others off, and s_j := x, occ_j := 1, fresh_j := 1.
- *Forgetting, slot 2L + 2.* A counter counts the cycles modulo 2^W. When it returns to 0, at the end of an *epoch* of E = 2^W C rounds, for each j: if fresh_j is off, occ_j is switched off, and fresh_j is switched off in any case.

**Lemma 4.** *Let t_p ≥ 2C + O(1). A sketch that takes part in a decision is the sketch of the pattern shown at the beginning or at the end of the two passes.*

*Proof.* At most one change of the pattern falls into the 2L slots. If it is in the first pass, the second pass gives the sketch of the new pattern. If it is in the second pass, the register holds the sketch of the old one. The decision takes place only if both passes agree. This includes the bit in whose computation the pattern changes, since this bit is computed once more in the other pass. ∎

*Proof of Theorem 1.* Choose W as the smallest number with E = 2^W C ≥ t_m + 4C + O(1). Since C = O(t_p) and t_p ≤ t_m, E = O(t_m).

An output that was chosen in a decision keeps occ_j for at least E − C rounds more, since the first end of an epoch only switches fresh_j off. It loses occ_j after at most 2E rounds if it is not chosen again.

Fix a window of t_m rounds, and consider all patterns shown in it or in the 5E + C rounds before. There are at most N₀ = O(t_m/t_p) + 2 of them. By Lemma 2 there is a choice L = O(log(t_m/δ)) such that with probability at least 1 − δ all their pairs are classified correctly by the threshold 5L/32. Assume this, and let H = 6E + t_m + O(t_p), so that all these patterns belong to one set of at most k centres. (E < 2(t_m + 4C + O(1)) gives the bound for H above.)

After the first 2E + C of these rounds, each stored sketch with occ_j on is that of a pattern of the interval, so an output matches a sketch if and only if its stored sketch is from the same cluster. Suppose that after these rounds two outputs j < j' are occupied with sketches of the same cluster. Both were chosen during the last 2E rounds. Then j was chosen last after j', since otherwise the pattern for which j' was last chosen would have matched j first. As long as both hold sketches of this cluster, j' is not chosen again. All outputs have the same ends of epochs, so j' is released no later than j, and at most 2E rounds after it was chosen last. A new pair of this kind never arises, since an unoccupied output is chosen only if none matches, and an occupied output is chosen only for a pattern of its own cluster. Hence after 4E + C rounds different occupied outputs belong to different clusters. If the present pattern matches no output, the clusters of the occupied outputs are different from its own, so at most k − 1 outputs are occupied, and an output is free.

Now let a pattern be shown for t_p = 2C + O(1) rounds. In this time a whole cycle has begun and has reached its decision, so an output of its cluster was chosen. In all later cycles the pattern matches the same output, and the others stay off. When a pattern of the same cluster is shown again within the window, its last decision was at most t_m + 3C rounds before the next one, so its output is still occupied and is chosen again. Patterns of different clusters in the window get different outputs, since an output changes its cluster only after its release, and this takes at least E − C ≥ t_m + 3C rounds after its last decision.

If the window begins less than 5E + C rounds after the start, the same holds, since all outputs are free at the start. ∎

## The network

A stored bit is a neuron with a self-loop of weight 2 and threshold 2. It is switched on by gates with weight 2 to it, and off by gates with weight −2.

- *Clock.* A gate that sees the first spike of an input starts a ring of D = O(B) neurons, which fire one after the other. One turn is a slot. The slots of a cycle are counted by 2L + 2 stored bits I_1, ..., I_{2L+2}, of which exactly one is on. The cycles are counted by W stored bits. A spike of the last neuron of the ring moves the slot counter on.
- *A bit of the sketch.* A register R with B stored bits is shared by all l. For each l there is one gate g_l with weight 1 from the inputs in S_l, weight |S_l| + 1 from I_l and from I_{L+l}, weight −2^b from bit b of R, and threshold |S_l| + 1. Only the gate of the present slot can fire, and it fires if and only if |X ∩ S_l| ≥ R. All digits of R are switched off at the start of each slot. The digits of min(|X ∩ S_l|, 2^B − 1) are found one after the other, from the highest one: a digit of R is switched on, and it is switched off again if no g_l fires. This takes 4 rounds for each digit. At the end the lowest digit of R is x_l.
- *Comparison.* The register x consists of L stored bits, written with two gates for each bit in the first pass. In the second pass one gate for each l reads x_l in its slot, and two gates compare it with the lowest digit of R. They switch on a stored bit `bad`, which blocks the decision and is switched off at the start of each cycle.
- *Decision.* For each j and l two gates test x_l > s_{jl} and x_l < s_{jl}. A gate with weight L + 1 from occ_j, weight −1 from the 2L test gates and threshold L + 1 − ⌊5L/32⌋ tests whether j matches. The first match and the first free output are found with O(1) gates for each j. The register x is copied to s_j by 2L gates.
- *Outputs.* Output j is itself a stored bit. It has only positive outgoing weights, and is switched on and off by the decision.

The number of auxiliary neurons is O(kL) for the stored sketches and the decision, O(L + B) for the sketch and the slots, and W = O(log t_m) for the epochs. In total this is O(k log(t_m/δ) + log(1/Δ)). A cycle has C = O(LB) rounds, and this gives t_p. ∎

## Patterns with different numbers of ones

In [1] it is assumed that all patterns have p ones, with the remark: "We conjecture that this assumption can be easily removed". Here it is removed for the network of this page, at the price of O(log n · log(t_m/δ)) more auxiliary neurons and α = 40. The bounds in [1] do not depend on n. Theorem 7 below shows that without the assumption some dependence on n is necessary.

**Theorem 5.** *Let the patterns and the centres be arbitrary non-empty sets of inputs. Under the other assumptions of Theorem 1 there is a network with O(k log(t_m/δ) + log n · log(t_m/δ) + log(1/Δ)) auxiliary neurons that solves the clustering problem with α = 40 and t_p = O(log(t_m/δ) · log(2/Δ)).*

The *class* of a pattern X is s(X) = ⌊log₂ |X|⌋. For each class i = 0, ..., ⌊log₂ n⌋ + 1 and l = 1, ..., L let S_{i,l} be independent random sets that contain each input independently with probability q_i = min(1/2, 1/(2Δ2^i)). Let x^i be the vector of the bits min(|X ∩ S_{i,l}|, 2^B − 1) mod 2. The sketch of X consists of x^s and x^{s+1} for its class s = s(X), and of s mod 3.

Two sketches, of X with class s and of Y with class s', are compared as follows. If s ≡ s' mod 3, compare x^s with y^{s'}. If s ≡ s' + 1, compare x^s with y^{s'+1}. If s + 1 ≡ s', compare x^{s+1} with y^{s'}. The sketches match if the two vectors differ in at most 5L/32 bits.

**Lemma 6.** *For fixed patterns X and Y, the comparison gives the wrong answer to the question whether X and Y have the same centre with probability at most e^{−L/60}.*

*Proof.* The mean of |X ∩ S_{i,l}| for i ≥ s(X) is at most 2^{s+1}/(2Δ2^s) = 1/Δ. So by Lemma 3 the cap 2^B − 1 changes the probabilities below by at most 2^{−15}, and we leave it out until the end. Let m = max(|X|, |Y|) and D = |X △ Y|. A pattern X and its centre C satisfy |X △ C| ≤ (Δ/40) max(|X|, |C|), so max(|X|, |C|) ≤ (40/39)|X| and |X △ C| ≤ Δ|X|/39.
For the same centre this gives D ≤ 2Δm/39. For different centres C and C', max(|C|, |C'|) ≥ (39/40)m, so D ≥ (39/40)Δm − 2Δm/39 > 0.92 Δm.

*Classes that differ by at most 1.* Then both vectors belong to the same class i = max(s, s'), and 2^i ≤ m < 2^{i+1}. A bit differs with probability (1 − (1 − 2q_i)^D)/2.
Let Δ2^i ≥ 1. For the same centre the probability is at most q_i D ≤ m/(39 · 2^i) < 2/39. For different centres it is at least (1 − e^{−2 q_i D})/2 ≥ (1 − e^{−0.92})/2 > 0.3.
Let Δ2^i < 1. Then q_i = 1/2. For the same centre D < 4/39, so X = Y. For different centres D > 0, and the probability is 1/2.

*Classes that differ by 2 or more.* Then min(|X|, |Y|) < m/2 and D > m/2, so the centres are different. The compared vectors belong to two different classes, whatever s and s' are modulo 3: they would belong to the same class only if s = s', s = s' + 1 or s + 1 = s'. So they are independent. A bit of x^i with i = s or i = s + 1 is 1 with probability (1 − (1 − 2q_i)^{|X|})/2. This is 1/2 if q_i = 1/2, and otherwise 2 q_i |X| ≥ 2^s/(Δ2^{s+1}) ≥ 1/2, so it lies between (1 − e^{−1/2})/2 > 0.19 and 1/2. The same holds for Y. Two independent bits that are 1 with probabilities a, b between 0.19 and 1/2 differ with probability a + b − 2ab ≥ 2 · 0.19 · 0.81 > 0.3.

In all cases the threshold 5/32 has distance at least 0.1 from the probability, also with the cap, and Hoeffding's inequality gives the claim. ∎

*Proof of Theorem 5.* The algorithm is that of Theorem 1 with these sketches. A pass has 2L slots, L for x^s and L for x^{s+1}, and s mod 3 is stored in the first pass and compared in the second one like the bits of the sketch. The rest of the proof of Theorem 1 uses only that all pairs are classified correctly.

In the network, for each i a gate tests whether |X| ≥ 2^i, and a gate z_i, with weight 1 from this test and weight −1 from the next one, fires if and only if s(X) = i. Instead of the gates g_l there are gates for each class i, each l and each of the two parts of the sketch. Such a gate has weight 1 from the inputs in S_{i,l}, weight n + 1 from its slot, weight n + 1 from z_i or z_{i−1}, weight −2^b from bit b of R, and threshold 2(n + 1). So only the gate for the present slot and the present class can fire. These are O(L log n) gates. The class modulo 3 is stored in three bits, in the register and for each output. For each output three gates compare the pairs of vectors above, and gates that read the classes modulo 3 enable one of them. This needs O(L) gates for each output.

The gates z_i pass on a change of the pattern two rounds later than the inputs do. Between the last test of a digit in one slot and the first one in the next slot there are more than two rounds, so a change of the pattern affects the computation of at most one bit. The class modulo 3 is written and compared in the first slot of the passes together with the first bit. So one of the two passes gives all bits and the class of the same pattern, and since the decision takes place only if the passes agree in all of them, Lemma 4 holds here too. ∎

If it is known in advance that all numbers of ones lie between p_min and p_max, the classes between them are enough, and log n can be replaced by 1 + log(p_max/p_min).

## Some dependence on n is necessary

For patterns with the same number of ones, the bounds of [1] and of Theorem 1 do not depend on n. For patterns with arbitrary numbers of ones, k ≥ 2, Δ ≤ 3/4, δ ≤ 1/4 and t_m ≥ 2t_p, the number of neurons and the persistence time cannot both be independent of n. In this section the neurons are those of the model, with the sigmoid, real weights and any λ > 0. The weights and biases may be random, but the network does not know the input in advance, and it is fixed in advance which inputs are excitatory.

**Theorem 7.** *Let k ≥ 2, 0 < Δ ≤ 3/4, δ ≤ 1/4 and t_m ≥ 2t_p, and let a network with N neurons that are not inputs (auxiliary neurons and outputs) solve the clustering problem for all patterns with arbitrary numbers of ones. Then N² log N + N log(2t_p) = Ω(log n).*

So N = Ω(min(√(log n / log log n), log n / log(2t_p))). This also holds if every pattern is equal to its centre, so for every α. Theorem 3 of [1] is not affected, since it assumes equal numbers of ones. If this assumption is removed, as it is conjectured to be possible in [1], then for these parameters at least one of the two bounds has to depend on n. Theorem 10 below shows that an additional term of order √(log n) in the number of neurons is enough.

**Lemma 8 (number of scales).** *Let z ∈ ℝ^d, and let v_1, ..., v_r > 0 be numbers of the form v_q = y_q · z with y_q ∈ {−1, 0, 1}^d and v_{q+1} ≤ v_q/2 for all q. Then r = O(d log d) for d ≥ 2.*

*Proof.* For a set I ⊆ {1, ..., r} let Y(I) = Σ_{q ∈ I} y_q, a vector with integer entries between −r and r. If 2^r > (2r + 1)^d, then Y(I) = Y(J) for two different sets I and J, so Σ_{q ∈ I} v_q = Σ_{q ∈ J} v_q. Let a be the smallest index that is in only one of the two sets. On one side the sum over the indices from a on that are not in both sets is at least v_a, and on the other side it is at most v_{a+1} + ... + v_r ≤ v_a − v_r < v_a. This is a contradiction. So 2^r ≤ (2r + 1)^d, and hence r = O(d log d). ∎

At least n/2 inputs are all excitatory or all inhibitory. We use only these, and we assume that they are excitatory. The other case is the same with the signs changed. Let m = ⌊log₄(n/2)⌋, take a uniformly random order of these inputs, and let X_i be the set of the first 4^i of them, i = 0, ..., m. Then X_0 ⊂ X_1 ⊂ ... ⊂ X_m, and X_i and X_{i+1} have the relative distance 3/4.

For a neuron u let W_i ≥ 0 be the sum of the weights from X_i to u. For an integer d we say that i < m *hits* the scale d at u if W_i < 2^{d+1} and W_{i+1} ≥ 2^d.

**Lemma 9.** *For every u and d the expected number of i that hit d is less than 3.*

*Proof.* Let i₁ be the largest i with W_i < 2^{d+1}. (If there is none, no i hits d.) An i hits d only if i ≤ i₁ and W_{i+1} ≥ 2^d. So the number of hits is at most 1 plus the number of i ≤ i₁ with W_i ≥ 2^d. For each t the event i₁ = t is determined by the sets X_t, ..., X_m. Given these sets and i₁ = t, the set X_{t−r} is a uniformly random subset of X_t with the fraction 4^{−r} of its elements. So its weight has the mean 4^{−r} W_{i₁} < 4^{−r} 2^{d+1}, and by Markov's inequality it is at least 2^d with probability less than 2 · 4^{−r}. The expected number of hits is less than 1 + 1 + Σ_{r ≥ 1} 2 · 4^{−r} = 8/3. ∎

*Proof of Theorem 7.* Fix the weights. Let T = 2t_p, γ = λ ln(32NT) and θ = λ/(8NT). For a neuron u with bias b and a set F of neurons that are not inputs, let c_F = b − Σ_{v ∈ F} w(v, u). If F and X_i fired in the round before, the potential of u is W_i − c_F.

*Good indices.* We call i *good* for u if W_{i+1} ≤ θ, or if for every F we have W_{i+1} ≤ c_F − γ or W_i ≥ c_F + γ. If i is good for u, then for every F the probabilities that u fires after F and X_i, and after F and X_{i+1}, differ by at most 1/(32NT). In the first case this holds since the function 1/(1 + e^{−x/λ}) has slope at most 1/(4λ). In the second case both probabilities are at most e^{−γ/λ}, or both are at least 1 − e^{−γ/λ}.

*There are few bad indices.* Let i be bad for u. Then W_{i+1} > θ, and there is an F with W_{i+1} > c_F − γ and W_i < c_F + γ. If c_F ≤ 3γ, then W_i < 4γ and W_{i+1} > θ, so i hits a scale d of a number in [θ, 4γ], that is, with 2^d ≤ 4γ and 2^{d+1} > θ. If c_F > 3γ, let a = c_F + γ. Then c_F − γ > a/2, so W_i < a and W_{i+1} > a/2, and i hits the scale ⌊log₂ a⌋ or the one below.
The numbers a = b + γ − Σ_{v ∈ F} w(v, u) have the form of Lemma 8 with d = N + 2. If they had r different scales, every second one of them would give a sequence as in Lemma 8. So they have O(N log N) scales. The interval [θ, 4γ] has O(log(NT)) scales, since γ/θ = 8NT ln(32NT). By Lemma 9 the expected number of indices that are bad for u is O(N log N + log(NT)), and the expected number of indices that are bad for some neuron is at most C(N² log N + N log T) with a constant C. (Let N ≥ 2, which holds since k ≥ 2.)

*Conclusion.* Suppose that this is less than m/4. For a uniformly random i < m, the probability over i and the order that i is bad for some neuron is then less than 1/4. This holds for every choice of the weights, so also on average over them. Consider two inputs: X_i for T rounds, and X_i for t_p rounds followed by X_{i+1} for t_p rounds. In both cases at most two centres occur. If i is good for all neurons, the two runs can be coupled such that they are equal with probability at least 1 − NT/(32NT) = 31/32, since in every round every neuron has almost the same probability to fire in both runs as long as the runs were equal before. In the first run the output after t_p rounds and the output after T rounds are the same with probability at least 1 − δ. In the second run they are different with probability at least 1 − δ. These probabilities are taken also over i and the order. So 1 − 2δ ≤ 1/4 + 1/32, which is false for δ ≤ 1/4. Hence C(N² log N + N log T) ≥ m/4 = Ω(log n). ∎

## A dependence on n of order √(log n)

**Theorem 10.** *Under the assumptions of Theorem 5 there is a network with O(k log(t_m/δ) + √(log n · log(t_m/δ) · log(2/Δ)) + log²(2/Δ)) auxiliary neurons that solves the clustering problem for patterns with arbitrary numbers of ones, with α = 80 and t_p = O(log(t_m/δ) · log²(2/Δ)).*

So for fixed k, Δ, δ and t_m the number of neurons is O(√(log n)), and by Theorem 7 it is Ω(√(log n / log log n)) for k ≥ 2, Δ ≤ 3/4, δ ≤ 1/4 and t_m ≥ 2t_p. In terms of all parameters the term with n does not matter as long as log n = O(k² log(t_m/δ) / log(2/Δ)).

The network of Theorem 5 has a gate for each size class and each bit of the sketch. Here one gate serves a block of many classes. Its weights have very different sizes, and a register that is shared by all bits of the sketch chooses the class. The weights are integers up to n^{O(log n)}. We assume that Δ ≥ 1/n. This is no restriction: two different sets have relative distance at least 1/n, so for a smaller Δ every pattern is equal to its centre, and Δ can be replaced by 1/n.

**Sketches.** Let e = ⌊log₂(1/Δ)⌋ and t(X) = max(⌊log₂ |X|⌋ − e, 0). For l = 1, ..., L each input v gets an independent random *level* h_l(v) with Pr[h_l(v) ≥ j] = 2^{−j} for j = 0, 1, 2, .... Let y_l^t(X) be the parity of the number of v ∈ X with h_l(v) ≥ t + 1. For each l and each class t let c_l(t) be a hash value of two bits, described below, such that for t ≠ t' at least one of the two bits differs with probability 1/2, always the same one for all l, and independently for different l. The sketch of X consists of y_l^t and c_l(t) for the two classes t = t(X) and t = t(X) + 1 and all l.

Two sketches match if there are a class t of the first and a class t' of the second one, not both the upper one of the two, such that the hash values differ in at most L/4 of the 2L bits and the parities in at most L/10 of the L bits.

**Lemma 11.** *For fixed patterns X and Y, the comparison gives the wrong answer to the question whether X and Y have the same centre with probability at most 4e^{−L/110}. This also holds if each parity is replaced by an arbitrary function of X, t and the levels h_l in an event that has probability at most 2^{−10} for each pattern X, each l and t ∈ {t(X), t(X) + 1} and depends only on X, t and h_l.*

*Proof.* As in Lemma 6, with 80 in place of 40: D ≤ 2Δm/79 for the same centre, and D > 0.96 Δm for different centres, where m = max(|X|, |Y|) and D = |X △ Y|. For the same centre the two numbers of ones differ by a factor below 2, so t(X) and t(Y) differ by at most 1.

*Different classes.* The hash values of two different classes differ in at most L/4 bits with probability at most e^{−L/8}, by Hoeffding's inequality for the bit that differs with probability 1/2. There are three pairs of classes to compare.

*The same class.* At most one of the three pairs consists of equal classes, and there is one if t(X) and t(Y) differ by at most 1, namely t = max(t(X), t(Y)). The hash values are then equal. The parities use the rate q = 2^{−(t+1)}. Put i = e + t. Since 1/(2Δ) < 2^e ≤ 1/Δ, we have 1/(4Δ2^i) < q ≤ 1/(2Δ2^i).
If t = 0, then m < 2^{e+1} ≤ 2/Δ and q = 1/2. For the same centre D < 4/79, so X = Y. For different centres the parities differ with probability 1/2.
If t > 0, then 2^i ≤ m < 2^{i+1}. For the same centre the parities differ with probability at most qD ≤ m/(79 · 2^i) < 0.026. For different centres 2qD > 0.48, and the probability is at least (1 − e^{−0.48})/2 > 0.19.
The replaced parities change these probabilities by at most 2^{−9}. So the threshold 1/10 has distance at least 0.07 from them, and Hoeffding's inequality gives e^{−2L · 0.07²} < e^{−L/110}. ∎

**The weights.** Divide the classes into a blocks of a' consecutive classes, so class t has the place f = t mod a' in the block u = ⌊t/a'⌋. Let 2^B ≥ 16/Δ with the smallest B, R = B + 6, M = n + 1 and P = a' − 1 + R. For each l and u there is one gate g_{l,u}. Input v has weight 0 to it if h_l(v) ≤ ua', and otherwise M^{min(h_l(v) − ua' − 1, P)}. So the weighted sum for X is Σ_i N_i M^i, where N_i is the number of v ∈ X with level ua' + 1 + i for i < P, and at least ua' + 1 + P for i = P. For the class t in block u with the place f, the parity y_l^t is that of N_f + N_{f+1} + ... + N_P.

The register has bits R_{i,b} for 0 ≤ i ≤ P and 0 ≤ b < B, with the weight −M^i 2^b to every g_{l,u}. The numbers N_{f+R}, N_{f+R−1}, ..., N_f are found in this order, each with its digits from the highest one, as in the network of Theorem 1. The numbers that are already found stay in the register. The sum of the terms with smaller i is at most n M^{i−1} < M^i, so it does not disturb the search. A ring of O(B) neurons runs once for each of these R + 1 numbers, a second ring of O(R) neurons counts them, and P + 1 stored bits, of which one is on, hold the present index i. The parity is stored in one bit, which is switched over whenever the lowest digit of the number that was just found is 1.
The result is right if N_i = 0 for all i > f + R and N_i < 2^B for all i ≥ f. In every other case it is still a function of X, t and h_l. For t ≥ t(X) the mean of the number of v ∈ X with level at least t + 1 is at most 1/Δ, as in Lemma 6. So N_i ≥ 2^B for some i ≥ f has probability at most 2^{−16} by Lemma 3, since these numbers add up to that number. By Markov's inequality N_i > 0 for some i > f + R has probability at most 2^{−R−1}/Δ ≤ 2^{−11}. The sum is less than 2^{−10}, as Lemma 11 asks for.

**The class.** For each block u > 0 a gate tests whether |X| ≥ 2^{e+ua'}. The neuron U_u has weight 1 from the test for u and weight −1 from the one for u + 1, as for the gates z_i before, where the test for u = 0 is always true while a pattern is shown. So exactly the U_u for the block of t(X) fires. For each f with 0 < f < a' one gate with weight 1 from all inputs, weight 1 − 2^{e+ua'+f} from U_u for all u, and threshold 1 tests whether |X| ≥ 2^{e+ua'+f}. In the same way this gives one neuron F_f for each place f = 0, ..., a' − 1, and exactly the one for the place of t(X) fires. With O(a + a') more gates the block and the place of t(X) + 1 are found, and one of the two classes is passed on. The class is t(X) in the slots of the first part of the sketch and t(X) + 1 in those of the second part. The gate g_{l,u} has weight M^{P+1} from the neuron for block u and from each slot of l, and threshold 2M^{P+1}. Its weighted sum from the inputs is at most nM^P < M^{P+1}, so only the gate for the present slot and block can fire, and it fires if and only if the sum is at least the value of the register. At the start of a slot the register, the index bits and the parity bit are switched off, and then the neuron for the place f switches on the index bit f + R, where f + R ≤ P. The slot counter moves on when the second ring has finished. The two hash bits for l are the values of two gates. One is the OR over a random half of the neurons U_u, where each u is taken with probability 1/2, and the other one is the OR over the neurons F_f chosen in the same way. If two classes differ, then their blocks or their places differ.

*Proof of Theorem 10.* The algorithm is that of Theorem 1 with these sketches, each part of which is computed twice. A change of the pattern reaches the gates through the class with a delay of O(1) rounds. The search in a slot begins only after this delay, and the results of a slot are stored at its end. So the change affects the results of at most one slot, and Lemma 4 holds for the slots in place of the bits. By Lemma 11 there is an L = O(log(t_m/δ)) such that all pairs are classified correctly with probability at least 1 − δ, and the proof of Theorem 1 applies.

*Size.* The stored sketches and the comparisons need O(kL) neurons, and the slots O(L). The gates g_{l,u} are La neurons. The register and the gates that set it need O((a' + R)B), the class O(a + a'), and the clock O(B + R + log t_m). Let T = ⌊log₂ n⌋ − e + 2 = O(log n), so that t(X) and t(X) + 1 are below T for all X. Let a be the smaller one of T and ⌈√(TB/L)⌉, and a' = ⌈T/a⌉. If a = T, then La ≤ L + √(LTB) and a' = 1. Otherwise La ≤ L + √(LTB) and a'B ≤ B + √(LTB). With B = O(log(2/Δ)) this gives the bound of the theorem. A slot takes O(RB) rounds and a cycle O(LRB) rounds. ∎

## Scope

- In Theorem 1, as in [1], all patterns have the same number p of ones. The numbers k, Δ, t_m and δ, and in Theorem 1 also p, are known when the network is built. The input is fixed independently of the random choices of the network, which are the sets S_l and S_{i,l}, the levels h_l and the hash values.
- An output of the pattern before may go on firing until the new pattern has been shown for t_p rounds.

**Lean.** `lean/PatternClustering/` holds a proof of the lower bound (Theorem 7) in Lean 4 with Mathlib, for networks with fixed weights.

- `Run.lean`: the network model `Net` with the sigmoid, its transition probabilities and the expected value of a function of the state after t rounds.
- `LowerBound.lean`: `Separates` states the two properties that the proof uses: after a pattern X has been shown for t rounds, the output stays the same with probability at least 1 − δ if X is shown for t' more rounds, and it is different with probability at least 1 − δ if a pattern Y at relative distance at least Δ is shown for t' rounds. The theorem `PatternClustering.lower_bound` says: if a network with N > 0 neurons, in which all outgoing weights of each input have one sign, has these properties for some start state, some output function of the state, Δ ≤ 3/4, δ ≤ 1/4 and t' > 0, then every m with 2 · 4^m ≤ n satisfies m ≤ (8/3)N(2⌈log₂(16Nt')⌉ + 2 · scales(N)), where scales(N) = 2(N + 1)(⌊log₂(N + 1)⌋ + 3). This is the bound N² log N + N log(2t_p) = Ω(log n) with explicit constants.
- `exists_separates`: for every n there is a network with these properties, so the statement has content.

`lean/axioms.txt` lists the axioms of these theorems: `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: Theorems 1, 5 and 10, and in Theorem 7 the average over random weights.

## Numerical check

`sim/cluster.py <seed> <seconds>` builds the network from threshold gates, checks that no bias is negative and that every neuron has one sign, starts with all neurons off, and tests the conditions of the problem on the outputs in every round after the first 2C + 20 rounds of a pattern. The centres have the smallest relative distance that is allowed (for p = 16 the smallest one that is possible), and more than k clusters occur over time, so that outputs are released and used again.

| n | p | Δ | k | L | B | Auxiliary neurons | C | Patterns shown | Right |
|---|---|---|---|---|---|---|---|---|---|
| 700 | 128 | 1/2 | 3 | 64 | 4 | 2,028 | 2,860 | 1,260 | 1,258 |
| 1,500 | 512 | 1/8 | 4 | 64 | 5 | 2,432 | 3,380 | 780 | 777 |
| 300 | 16 | 1/16 | 3 | 40 | 5 | 1,315 | 2,132 | 1,560 | 1,560 |
| 700 | 128 | 1/2 | 3 | 96 | 2 | 2,976 | 3,104 | 240 | 240 |

In every run with a wrong pattern the sketches of two patterns were misclassified. This is the error event of Lemma 2, and the values of L and B here are smaller than the proof needs. In the last row the cap 2^B − 1 = 3 on the size of an intersection is often reached. Without the second pass of the sketch the same test finds wrong patterns. These runs and those of the next two tables use exact gates.

`sim/sizes.py <seed> <seconds>` does the same for the network of Theorem 5. The centres have between 1 and 329 ones, many of them are nested in each other, and many pairs have a relative distance close to Δ.

| n | Δ | k | L | Relative distance to the centre | Auxiliary neurons | C | Patterns shown | Right |
|---|---|---|---|---|---|---|---|---|
| 400 | 1/2 | 3 | 48 | ≤ Δ/40 | 4,166 | 4,268 | 720 | 720 |
| 600 | 1/8 | 3 | 48 | ≤ Δ/40 | 4,279 | 5,820 | 280 | 280 |
| 400 | 1/2 | 3 | 64 | ≤ Δ/16 | 5,478 | 5,676 | 100 | 100 |

For small patterns Δ/40 allows no difference to the centre at all, and the last row therefore uses larger differences than Theorem 5 allows.

`sim/adaptive.py <seed> <seconds>` does the same for the network of Theorem 10, with Δ = 1/2, k = 2, L = 30, B = 3 and R = 5, which is smaller than the proof needs, and relative distances up to Δ/16 to the centre.

| n | Blocks × classes in a block | Auxiliary neurons | C | Patterns shown | All bits of the stored sketch right | Output right |
|---|---|---|---|---|---|---|
| 60 | 2 × 3 | 4,444 | 20,496 | 193 | 193 | 193 |
| 100 | 4 × 2 | 4,497 or 4,498 | 20,496 | 175 | 175 | 171 |

The four wrong outputs are in runs in which the sketches of two patterns were misclassified. No output was released and used again in these runs. This part of the network is the same as in the two networks before.

`sim/sigmoid.py <seed> <seconds> [values of 1/λ]` repeats these tests with the sigmoid of the model: a neuron with threshold T and weighted sum s has the potential 2s − 2T + 1 and fires with probability 1/(1 + e^{−pot/λ}), independently in every round. A gate error is a neuron that does not do what the exact gate does. A run consists of 30, 20 or 10 patterns, and it is right if all outputs are right.

| Network | Patterns in a run | Runs, right for 1/λ = 12 | 1/λ = 16 | 1/λ = 20 | 1/λ = 24 | Gate errors for 1/λ = 12, 16, 20, 24 |
|---|---|---|---|---|---|---|
| Theorem 1, n = 700, Δ = 1/2, k = 3 | 30 | 3, 0 | 3, 1 | 3, 3 | 7, 7 | 3,568, 56, 0, 1 |
| Theorem 5, n = 400, Δ = 1/2, k = 3 | 20 | 2, 0 | 2, 0 | 2, 1 | 4, 4 | 4,318, 69, 2, 0 |
| Theorem 10, n = 60, Δ = 1/2, k = 2 | 10 | 1, 0 | 1, 0 | 1, 1 | 2, 2 | 6,225, 118, 0, 0 |

So 1/λ has to grow with the logarithm of the number of neurons times the number of rounds, as stated in the section on the model. No run without a gate error was wrong.

`sim/scales.py <seed>` estimates the expected number of hits in Lemma 9 for nine distributions of weights and n = 4⁷. The largest value is 2.0, and the bound is 3.

## References

1. Y. Hitron, N. Lynch, C. Musco, M. Parter. Random sketching, clustering, and short-term memory in spiking neural networks. ITCS 2020, LIPIcs 151, 23:1-23:31.
2. E. Kushilevitz, R. Ostrovsky, Y. Rabani. Efficient search for approximate nearest neighbor in high dimensional spaces. SIAM Journal on Computing 30(2), 457-474, 2000.
