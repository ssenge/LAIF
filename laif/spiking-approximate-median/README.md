# Approximate median of a data stream with O(ε⁻¹ log n + log m) spiking neurons

23 December 2026

A spiking network sees a stream of up to m numbers from {1, ..., n} and has to know a number whose rank is close to the middle. The known network [1] does a binary search with one Count-Min sketch for each of the log n dyadic partitions of {1, ..., n}. The network below stores O(1/ε) numbers of the stream and finds the median among them by a binary search over the digits.

| Constant error probability | Previous best bound [1] | Here (Theorem 1) | Status |
|---|---|---|---|
| Neurons | O(ε⁻¹ · poly(log m, log n)); with the sizes given in [1] we count O(ε⁻¹ · log² n · (log log n)² · log m) for the main part | O(ε⁻¹ log n + log m) | Proof.paper |
| Rounds for each item | O(log log n + log m), and O(log n (log log n + log m)) for a query | O(log n + log³(1/ε)), with the output after every item | Proof.paper |

The product in the second column is our own count: log n sketches with O(ε⁻¹ log n · log log n · log m · log log n) neurons each, the size stated in [1]; the counters of the sketches alone give one factor log log n less. The network of [1] has threshold gates with random weights, and the network here uses probabilistic gates as coins. To our knowledge the bound is new for spiking networks. The method, a hierarchy of compactors with a sampler, is known for streaming algorithms [2].

## Model

The model is that of [1]. The network works in common rounds. A neuron is a threshold gate, which fires in a round if and only if the weighted number of its incoming neighbours that fired in the round before is at least its threshold. Every neuron is excitatory or inhibitory. As in [1], a neuron may also be a probabilistic gate, which fires with probability 1/(1 + e^{−s}) for the potential s. The network below has O(log m + log(1/ε)) such neurons, all with potential 0, so they are fair coins in every round. The network of [1] has only threshold gates and takes its randomness from the weights.

Time is divided into *slots* of P rounds. In every slot one of the n input neurons fires in all rounds, or none does. So the same number can come several times in a row. All neurons except the inputs are counted. With the inputs in binary the result is the same.

Let N ≤ m be the number of items so far, and for a value x let R(x) be the number of items that are at most x. A value y is an *ε-approximate median* if R(y) ≥ (1/2 − ε)N and R(y − 1) ≤ (1/2 + ε)N. (If all items are different, this is the condition of [1] up to rounding. With repeated values the condition R(y) ∈ [(1/2 − ε)N, (1/2 + ε)N] can be impossible.)

## Theorem 1

*For all n, m ≥ 2 and 0 < ε < 1/2 there is a network with O(ε⁻¹ log n + log m) neurons and slots of O(log n + log³(1/ε)) rounds with the following property. For every fixed stream and every fixed slot with N ≥ 1, the outputs show at the end of this slot, with probability at least 2/3, an ε-approximate median y of the items so far, as the binary digits of y − 1. The output is always an item of the stream.*

With O(log(1/δ)) independent copies and the median of their outputs the error probability is at most δ, since the ε-approximate medians form an interval.

## The stored items

Let k = 2^a be the power of two with 5/ε ≤ k < 10/ε. So a ≥ 4. There are *levels* h = 0, ..., a. Level h has room for

k_h = 2^{a − ⌊(a − h)/2⌋} items.

So k_a = k_{a−1} = k, all k_h are even, k_{h+1} ∈ {k_h, 2k_h}, and Σ_h k_h < 4k. Further k places are for the *past*.

**Epochs.** Epoch 0 consists of the first k items. Epoch j ≥ 1 consists of the next k 2^{j−1} items, so k 2^j items have been seen at its end. In epoch j ≥ 1 we give an item in level h the weight 2^{h−a} W and an item in the past the weight W, where W = 2^{j−1}. In epoch 0 only level a is used, with weight 1. When the last item of epoch j has been processed, including the step at the end of the epoch below, the network is in epoch j + 1. So at the end of every slot in epoch j ≥ 1 we have N ≥ k 2^{j−1}, and the epochs 0, ..., j − 1 have ended.

**Entry.** In epoch 0 and in epochs 1 ≤ j ≤ a + 1 every item of the stream enters the level e = a − max(0, j − 1), whose weight is 1. In epochs j > a + 1 the items are divided into groups of g = 2^{j−1−a} consecutive items, and at the end of a group one item of it, chosen uniformly, enters level 0, whose weight is g.

**Compaction.** When a level h < a is full, its items are sorted, a fair coin decides between the items at even and at odd positions, and the chosen k_h/2 items move to level h + 1. The level is empty after that. This is done for h = 0, 1, ..., a − 1 in this order in every slot.

**End of an epoch.** When level a is full, it has k items. In epoch 0 they become the past. In epoch j ≥ 1 they are sorted together with the k items of the past, a fair coin decides between even and odd positions, and the chosen k items are the new past. Level a is empty after that, and the next epoch begins.

**Lemma 2.** *Level a is full exactly after the last item of an epoch, and then all other levels are empty. No level ever overflows. At the end of every slot the sum of all weights is N', the number of items without those of the unfinished group.*

*Proof.* In epoch j ≥ 1 altogether 2^{a−e} k items or chosen items enter level e: this is k 2^{j−1} for e = a − (j − 1), and k 2^{j−1}/g = 2^a k for e = 0 in the later epochs. By induction level h ≥ e gets 2^{a−h} k items in the epoch, since a compaction halves the number. This is a multiple of k_h, because both are powers of two and k_h ≤ k. So level h is empty after its last item, and level a has k items.
Items arrive in level h + 1 in blocks of k_h/2, or one by one if h + 1 = e, and k_h/2 divides k_{h+1}. So a level is filled exactly, and it is emptied in the slot in which it becomes full. A compaction halves the number of the items and doubles the weight. At the end of epoch j ≥ 1 we have 2k items of weight W, and k items of weight 2W remain, which is the weight of the past in epoch j + 1. ∎

**Answer.** Let R̂(x) be the sum of the weights of all stored items that are at most x. The output is the smallest y with R̂(y) ≥ N'/2. Since R̂ grows only at stored items, y is an item of the stream.

## The error

Fix the stream, a slot with N ≥ 1 and a value x. Let R'(x) be the number of the items without the unfinished group that are at most x.

**Lemma 3.** *In epoch 0 we have R̂ = R. In epoch j ≥ 1 the error R̂(x) − R'(x) has mean 0 and variance at most (10/3) W², where W = 2^{j−1}.*

*Proof.* The error is a sum of changes, one for every random choice, and we show that each has mean 0 for every outcome of the earlier choices. Then the variances of the changes add up.

*Compaction.* Let 2q items of weight w be compacted, and let r of them be at most x. In sorted order these are the first r. If r is even, r/2 items at most x remain for both outcomes, and R̂(x) does not change. If r is odd, (r ± 1)/2 remain, and R̂(x) changes by ±w with probability 1/2 each. So the variance is at most w².

*Levels in epoch i.* With V = 2^{i−1}, level h < a gets at most 2^{a−h} k items, and it has at most 2^{a−h} k/k_h compactions with w = 2^{h−a} V. The sum of the variances is at most

V² Σ_{h<a} 2^{h−a} k/k_h = V² Σ_{d=1}^{a} 2^{−d + ⌊d/2⌋} ≤ V² Σ_{d≥1} 2^{−⌈d/2⌉} = 2V².

For the epochs i = 1, ..., j this gives at most 2 Σ 4^{i−1} ≤ (8/3) W².

*Ends of the epochs.* Epochs i = 1, ..., j − 1 have ended with one compaction of items of weight 2^{i−1}. This gives at most Σ_{i<j} 4^{i−1} ≤ W²/3.

*Sampler.* If a group of g items has r items that are at most x, the chosen item changes the error by g − r with probability r/g and by −r otherwise. This has mean 0 and variance r(g − r) ≤ g²/4. Epoch i has at most 2^a k = k² groups with g = V/k. So this part is at most Σ_i k² V²/(4k²) ≤ W²/3.

The sum is at most (8/3 + 1/3 + 1/3) W². ∎

*Proof of the error bound of Theorem 1.* In epoch 0 the output is an exact median. Let j ≥ 1. Then N ≥ kW. The unfinished group exists only if g > 1, and it has fewer than g = W/k ≤ N/k² items. So N − N' ≤ N/k² and R(x) − N/k² ≤ R'(x) ≤ R(x) for all x.

Let y be the output. If R(y) < (1/2 − ε)N, let x be the largest value with R(x) < (1/2 − ε)N. Then y ≤ x and R̂(x) ≥ R̂(y) ≥ N'/2 ≥ N/2 − N/(2k²), so R̂(x) − R'(x) > (ε − 1/k²)N. If R(y − 1) > (1/2 + ε)N, let x be the smallest value with R(x) > (1/2 + ε)N. Then x ≤ y − 1 and R̂(x) < N'/2 ≤ N/2, so R'(x) − R̂(x) > (ε − 1/k²)N.

Both values x depend only on the stream. By Chebyshev's inequality each of the two events has probability at most (10/3) W²/((ε − 1/k²)² N²) ≤ (10/3)/((ε − 1/k²) k)². Since k ≥ 5/ε and ε < 1/2, we have 1/k² ≤ ε²/25 ≤ ε/50, so (ε − 1/k²)k ≥ 4.9, and the probability is at most 0.14. Both together have probability at most 0.28 < 1/3. ∎

## The network

Let ℓ = ⌈log₂ n⌉. A neuron that would need outgoing weights of both signs is replaced by two copies. A stored bit is a neuron with a self-loop of weight 2 and threshold 2. It is written in one round by two gates: one with an edge of weight 4 if the new value is 1, and one with an edge of weight −2 if it is 0. Both gates are open only if a *clock neuron* and the condition for writing are on. The new values are functions of the stored bits, and they are computed between two times of writing. So a stored bit can be used for its own new value.

**Clock.** A ring of P neurons gives the time inside a slot. One neuron of it fires in round 0.

**Places.** Each of the 5k places has ℓ bits for the value (as a number from 0 to n − 1) and one *valid* bit. The places of a level form a row, and new items enter at its beginning: the row moves by one place if a single item enters, and by k_h/2 places if a block comes from level h. So a level is full if its last place is valid, and no addresses are needed. The past and level a together form a row of 2k places.

**Sorting.** A row of K = 2^b places is sorted by the bitonic sorting network in the form of [3]: b phases of b steps. In every step all items are moved by the same perfect shuffle, from place i to place 2i for i < K/2 and to place 2i − K + 1 for i ≥ K/2. After that, K/2 comparators act on the places (2i, 2i + 1), and each of them sorts upwards, sorts downwards, or does nothing. In step s of phase p put u = p + s − b. The comparators act if u ≥ 1. Comparator i sorts downwards if p < b and bit u − 1 of i is 1, and otherwise upwards.
Two threshold gates compare two numbers of ℓ bits, with weights ±2^q. The direction is one OR gate for each comparator, which reads those of b common lines that belong to the bits 1 of i. So a row of K places needs O(Kℓ) neurons for sorting, and a step takes O(1) rounds. The common lines, which are driven by the clock, are O(b) neurons.

For all rows together this gives O(kℓ) neurons, and the b² steps for each of the a + 1 rows give O(log³ k) rounds in each slot. After the sorting, one gate for each bit selects the even or odd places with the coin of this level, and the chosen half is written into the next row while the row itself is cleared. At the end of epoch 0 level a is copied to the past without sorting and without a coin.

**Counters.** The epoch is stored as follows: one bit shows whether epoch 0 is over, a + 1 bits show the entry level e with exactly one of them on, and ⌈log₂(m + 1)⌉ bits s_q show log₂ g in unary, so s_q = 1 if and only if 2^q < g. In round 0 the entry level is a and all other bits are 0. At the end of epoch 0 only the first bit changes. At the end of a later epoch the entry level goes down by one if e ≥ 1, and if e = 0, the next bit s_q is switched on.
A counter c of ⌈log₂(m + 1)⌉ bits counts the items of the group. It is increased with O(log m) gates in O(1) rounds. In the first slot of a group with an item a random number U is stored, whose bit q is a coin if s_q = 1 and 0 otherwise. So U is uniform in {0, ..., g − 1}. The item with c = U is copied to a place for the chosen item. The group ends if Σ_q (c_q − s_q) ≥ 0 before the increase, since c < g. For g = 1 this happens with every item. This makes O(log m + ℓ) neurons.

**Coins.** Each coin is a probabilistic gate without inputs and with threshold 0. It fires in every round with probability 1/2, independently of everything else. Its only outgoing edge goes to a threshold gate that repeats it one round later. Two copies of a probabilistic gate would be independent, so only this threshold gate is replaced by two copies, and both always agree. The network reads a coin only in one round of the slot.

**Reading the answer.** The digits of y − 1 are found from the first to the last. For digit i let M be the number with the digits found so far, digit i equal to 0 and all later digits equal to 1. For every place one threshold gate shows whether it is valid and its value is at most M. One threshold gate compares twice the sum of the weights of these places with the sum of the weights of all valid places. Here the weights 2^h for level h and 2^a for the past are used, so the numbers do not depend on the epoch. If the first number is at least the second one, digit i is 0, and otherwise it is 1. This is the binary search for the smallest y with R̂(y) ≥ N'/2. It takes O(1) rounds for each digit and O(k + ℓ) neurons. The result is copied to ℓ output bits in one round.

**Sum.** The network has O(kℓ + log m + P) neurons. The slots have P = O(ℓ + log³ k) rounds, and log³ k = O(k). With k < 10/ε this is O(ε⁻¹ log n + log m). ∎

## Scope

- The stream is fixed independently of the coins.
- The error probability is for each fixed slot.
- The constants are not optimized.

Not formalized: Theorem 1.

## Numerical check

`sim/median.py <seed> <seconds>` runs the stored items for k = 8, 16, 32, 64 and streams of different shapes, checks the sum of the weights and that the output is in the stream, and measures the error of the rank. In 2,497 streams, 1,051 of them with groups of more than one item, its root mean square was at most 0.35 N/k.

`sim/gates.py <seed> <seconds>` builds the network from threshold gates that are all excitatory or inhibitory, for (k, n) = (2, 16), (4, 16), (8, 32), with 935 to 3,923 neurons. In 95 streams of 40 to 100 items all stored bits and the outputs agreed with `median.py` at the end of every slot, with groups of up to 8 items. These sizes test the wiring and the timing, not the error or the asymptotic number of neurons.

## References

1. Y. Hitron, C. Musco, M. Parter. Spiking neural networks through the lens of streaming algorithms. DISC 2020, LIPIcs 179, 10. arXiv:2010.01423.
2. Z. Karnin, K. Lang, E. Liberty. Optimal quantile approximation in streams. FOCS 2016.
3. H. S. Stone. Parallel processing with the perfect shuffle. IEEE Transactions on Computers C-20, 1971.
