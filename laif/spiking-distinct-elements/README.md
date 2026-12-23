# Distinct elements in a data stream with O(1/ε² + log n) spiking neurons

23 December 2026

A spiking network sees a stream of items from {1, ..., n}, each presented for a fixed number of rounds, and has to know at any time approximately how many different items it has seen. The known network implements the LogLog algorithm: it has 1/ε² buckets, and each one stores a number of log log n bits [1]. The network below stores all buckets together in O(1/ε²) neurons and this is optimal up to a constant factor for n^{-1/2} ≤ ε ≤ 1/2.

| | Previous best bound [1] | Here (Theorem 1) | Status |
|---|---|---|---|
| Neurons, error probability at most 1/3 | O(ε⁻² log log n + log n) for the buckets and the hash function; lower bound Ω(ε⁻² + log n) | O(ε⁻² + log n), which is Θ(ε⁻² + log n) for n^{-1/2} ≤ ε ≤ 1/2 | Proof.paper |
| Rounds for which an item is presented | O(log log n) | O(log(1/ε) + log log n) | Proof.paper |

The bounds of [1] are for its auxiliary neurons, and its outputs show the logarithm of the estimate. Here the outputs are counted and show the estimate itself. To our knowledge the bound is new for spiking networks. The matching bound for streaming algorithms, counted in bits, is known [2, 3].

## Model

The model is that of [1]. The network works in common rounds. A neuron is a threshold gate: it fires in a round if and only if the weighted number of its incoming neighbours that fired in the round before is at least its threshold. Every neuron is excitatory (outgoing weights ≥ 0) or inhibitory (≤ 0). There are n input neurons, and item i is presented by firing of input i for P consecutive rounds, the *persistence time*.
The weights of the edges are chosen at random once, before the stream and independently of it. We draw the weights of the edges of different inputs independently; those of one input may depend on each other.
All other neurons, including the outputs, are counted. For a fixed stream and a fixed time let F be the number of different items presented so far. The network *solves the problem with error ε* if with probability at least 2/3 the outputs show in binary a number F̂ with |F̂ − F| ≤ εF, after the last item has been processed.

## Theorem 1

*For all n ≥ 2 and 0 < ε < 1 there is a network with O(ε⁻² + log n) neurons and persistence time O(1 + log(1/ε) + log log n) that solves the problem with error ε. For n^{-1/2} ≤ ε ≤ 1/2 every such network needs Ω(ε⁻² + log n) neurons.*

The lower bound has two parts. The term ε⁻² is the communication bound of [1, Lemma 25], where the random weights are public coins; its streams need Cε⁻² different items for a constant C, hence the condition on ε. If this exceeds n, the bound is used for the error √(C/n) = O(ε), and for constant ε the term is constant. The term log n comes from the output: for F = n the number F̂ is at least n/2 and needs at least log₂ n − 1 binary digits.

With O(log(1/δ)) independent copies and the median of their outputs the error probability is at most δ, as in [1].

## The registers

Let Λ = ⌈log₂ n⌉. Let r = Θ(ε⁻² + log log n) be the number of *cells* and g = Θ(log r + log log n) with g ≥ 20 the size of a *block* of cells, where r is a multiple of g; the constants are fixed in the proof. Every item i has a random cell j(i), uniform among the r cells, and a random level λ(i) ∈ {0, ..., Λ} with P(λ(i) ≥ t) = 2^{−t} for t ≤ Λ. The pairs are independent for different items, and j(i) and λ(i) are independent.

Let m_j be the maximum of λ(i) + 1 over all items i seen so far with j(i) = j, and 0 if there are none. Let T_t be the number of cells with m_j > t. So T_t is the number of cells hit by items of level at least t. It grows with time and decreases in t.

The network keeps

- a *base* a, which is meant to be min{t : T_t < r/2},
- for every cell the value v_j = max(m_j − a, 0),
- the counters C_k = T_{a+k} for 0 ≤ k ≤ 6g.

**Blocks.** The values of a block of g cells are stored together as the string 1^{v} 0 for one cell after the other. If the sum of the values in a block is at most 6g, this string has at most 7g bits. One more bit of the block, the *tag*, is the parity of the base for which it was written. So all blocks together have (r/g)(7g + 1) ≤ 8r bits.

**Cycle.** In one cycle the network reads the presented item, if there is one, with cell j and level λ, and does the following.

1. It loads the block of j. If the tag is not the parity of a, it replaces every value v by max(v − 1, 0). It replaces v_j by v' = max(v_j, λ + 1 − a), adds 1 to C_k for v_j ≤ k < v', and stores the block with the tag of a.
2. It loads the block to which a pointer points, brings it to the base a in the same way, stores it, and moves the pointer to the next block in cyclic order.
3. If C_0 ≥ r/2, it replaces a by a + 1 and C_k by C_{k+1}, with 0 for the last counter.

An item that is read a second time changes nothing in step 1. So the registers do not depend on repetitions, apart from the pointer.

**Estimate.** Let F̂₀ = 2^a · r · (−ln(1 − C_0/r)).

## Correctness of the registers

Write x_t = F 2^{−t}/r. The indicators "item i falls into cell j and has level at least t" are negatively associated over all cells, and for functions of disjoint sets of cells the same holds for the levels: for one item at most one cell is hit, so (f − f(0))(g − g(0)) = 0 for increasing functions f, g of disjoint sets of cells, and the covariance of f and g is −E(f − f(0))E(g − g(0)) ≤ 0; independent families can be put together [4]. So the numbers m_1, ..., m_r are negatively associated, Hoeffding's bound holds for T_t, and expectations of products of increasing functions of different m_j are at most the products of the expectations.

For the stream and a level t ≤ Λ let F_t be the first number of different items with F_t 2^{−t}/r ≥ 0.8, so F_t 2^{−t}/r ≤ 0.8 + 1/r. If the stream has fewer different items, we continue it by further items for the analysis. We use E T_t = r(1 − (1 − 2^{−t}/r)^F), which lies between r(1 − e^{−x_t}) and r(1 − e^{−x_t}) + 1.

**Lemma 2.** *With probability at least 0.95 the following holds for all t ≤ Λ at all times.*

*(i) When T_t reaches r/2, at most F_t different items were seen, and T_{t+1} ≤ 0.4 r.*
*(ii) As long as T_t < r/2, or F ≤ F_t, every block has Σ max(m_j − t, 0) ≤ 6g.*

*Proof.* At F = F_t we have E T_t ≥ (1 − e^{−0.8}) r ≥ 0.55 r and E T_{t+1} ≤ (1 − e^{−0.4−1/r}) r + 1 ≤ 0.35 r for large r. By Hoeffding's bound T_t ≥ r/2 and T_{t+1} ≤ 0.4 r at this time, except with probability 2e^{−cr} for a constant c > 0. Both numbers grow with time, so (i) follows.
For (ii) let v = max(m_j − t, 0) at F = F_t. For k ≥ 0 we have P(v > k) ≤ F_t 2^{−t−k}/r ≤ 2^{−k}, since 0.8 + 1/r ≤ 1. So E √2^v ≤ 1 + Σ_{k≥0} (√2^{k+1} − √2^k) 2^{−k} = 1 + (√2 − 1)/(1 − 1/√2) = 1 + √2. By negative association the sum over a block exceeds 6g with probability at most (1 + √2)^g 2^{−3g} < e^{−g}.
If T_t < r/2, then F < F_t by (i), and the sums grow with time. There are Λ + 1 levels and r/g blocks, so the probability of a failure is at most (Λ + 1)(2e^{−cr} + r e^{−g}). This is at most 0.05 if r ≥ C log log n and g ≥ C(log r + log log n) for a suitable constant C. ∎

**Lemma 3.** *If the event of Lemma 2 holds and T_Λ < r/2, then after every cycle a = min{t : T_t < r/2}, C_k = T_{a+k} for 0 ≤ k ≤ 6g, and every block holds the values of its cells for the base a or for the base a − 1, as its tag says.*

*Proof.* Induction over the cycles. At the start a = 0 and all values are 0. Let a be the base in a cycle. Before step 3 of an earlier cycle made a the base, T_{a−1} reached r/2, and by (i) T_a ≤ 0.4 r then. Each cycle reads at most one item and raises T_a by at most 1.
So at least 0.1 r cycles pass until T_a ≥ r/2. Since g ≥ 20, these are more than r/g cycles, and the pointer visits every block in them. So when the base becomes a + 1, all blocks hold their values for the base a, and the claim on the tags holds at all times.
A block with values for the base a − 1 contains max(m_j − a + 1, 0) for its cells, from which step 1 computes max(m_j − a, 0). A cell that is hit by the item gets max(m_j − a, λ + 1 − a, 0). So the values are right. The strings are short enough by (ii): the values of a block for the base t were last changed while T_t < r/2 or in the cycle in which T_t reached r/2, and then F ≤ F_t.
All values are at most 6g, so T_{a+k} = 0 for k ≥ 6g, and the counters C_k are right after steps 1 and 3. Since T_{a+1} ≤ 0.4 r when T_a reaches r/2, one step of the base per cycle is enough. ∎

For F ≤ n we have E T_Λ ≤ n 2^{−Λ} ≤ 1, so T_Λ < r/2 fails with probability at most 2/r.

## Correctness of the estimate

Fix a time, with F ≥ 1 different items. Put p_t = 2^{−t}/r and G_t(y) = ln(1 − y/r)/ln(1 − p_t). Then G_t(E T_t) = F, since 1 − E T_t/r = (1 − p_t)^F.

*Variance.* (1) Var T_t ≤ E T_t ≤ r x_t for all t, by negative association. (2) Var T_0 ≤ F²/r: by the Efron-Stein inequality Var T_0 ≤ ½ Σ_i E(T_0 − T_0^{(i)})², where item i gets a new cell in T_0^{(i)}. The difference is at most 1, and it is 0 if neither the old nor the new cell of i contains another item. So the expectation is at most 2F/r.

*Range of the base.* Let t_1 be the smallest t ≥ 0 with x_t ≤ 0.6. If t_1 > 0, then x_{t_1} > 0.3. By (1) and Chebyshev's inequality we have, except with probability O(1/r), T_{t_1} < r/2, since E T_{t_1} ≤ 0.4512 r + 1. In the same way T_t ≥ r/2 for the largest t with x_t ≥ 0.8, if there is one: then x_t < 1.6, so Var T_t ≤ 1.6 r, and E T_t ≥ r(1 − e^{−x_t}) ≥ 0.55 r.
The T_t decrease in t. So the base a satisfies a ≤ t_1 and x_a < 0.8. There are at most two such levels: t_1, and t_1 − 1 if x_{t_1−1} < 0.8. Both are at most Λ, since x_Λ ≤ 1/r.

*Error.* Let t be one of these levels. Then E T_t ≤ r(1 − e^{−0.8}) + 1 ≤ 0.56 r. For y ≤ 0.56 r we have |G_t'(y)| = 1/((r − y)|ln(1 − p_t)|) ≤ 2.3 · 2^t. With probability at least 1 − 1/s² the number T_t differs from its mean by at most s times the bound on the standard deviation. If t = a, then T_t < r/2, and so

- for t = 0: |G_0(T_0) − F| ≤ 2.3 s F/√r;
- for t ≥ 1: x_t > 0.3, so 2^t = F/(x_t r) and |G_t(T_t) − F| ≤ 2.3 · F/(x_t r) · s √(r x_t) ≤ 4.2 s F/√r.

We take s² = 20. For r ≥ Cε⁻² with a suitable constant C the error is at most εF/8 at both levels, except with probability 0.1. The estimate F̂₀ has p_t in place of −ln(1 − p_t), which changes it by a factor between 1 and 1 + 1/(r − 1). So |F̂₀ − F| ≤ εF/4. All failures together have probability at most 0.05 + 0.1 + O(1/r) < 1/3.

## The network

All parts are built from threshold gates. A neuron that would need outgoing weights of both signs is replaced by two copies.

**Clock.** A ring of P₀ neurons gives the time inside a cycle, where P₀ = O(log g). One neuron of the ring fires in round 0. The persistence time is P = 2P₀ + D, where D = O(log(1/ε) + log log n) is the depth of the output part below. So for every item a whole cycle that reads it ends at least D rounds before the end of its presentation, and in the first round of a cycle at most one item is read.

**Reading an item.** Let the first round of a cycle be marked by the neuron c. The neurons that take over the item have threshold 2, an edge of weight 1 from c, and edges of weight 1 from the inputs i for which the condition holds:

- one neuron for each of the r/g blocks: the cell j(i) lies in this block,
- ⌈log₂ g⌉ neurons for the binary digits of the position of j(i) in its block,
- ⌈log₂(Λ + 1)⌉ neurons for the binary digits of λ(i), and one neuron that shows that an item is present.

These neurons keep their value by self-loops until the end of the cycle, when they are reset. So the hash function is given by the random weights, and it needs no other neurons.

**Memory.** Every one of the at most 8r bits is a neuron with a self-loop. For each bit a constant number of gates serves for reading (the AND of the bit and the line of its block, followed by one OR for each of the 7g + 1 positions in a block) and for writing (set and reset, each the AND of the line of the block, a clock signal and the new value). The pointer is a second set of r/g lines, a ring in which one neuron is on, also at the start. The bits of a and of the counters are written only when they change. This makes O(r) neurons.

**One shared circuit.** Decoding a block, comparing the tag with the parity of a, subtracting 1 from all values, computing max(v_j, λ + 1 − a), encoding, updating the 6g + 1 counters of O(log r) bits and a, and comparing C_0 with r/2 are computations on O(g log r + log log n) bits. In a string of at most 7g bits the value of the cell at a position is found by counting zeros and ones in prefixes. So there is one circuit with (g + log r + log log n)^{O(1)} threshold gates and depth O(log g) for all of this. It is used twice in each cycle, for the block of the item and for the block of the pointer.
Since g = O(log r + log log n), its size is (log r)^{O(1)} + (log log n)^{O(1)} = O(r + log n).

**Output.** Let κ = ⌈log₂(1/ε)⌉ + 4. For every number y with 0 ≤ y < r/2 the circuit has a neuron that is on if C_0 = y (two comparisons of the binary number C_0 with a constant), and these neurons drive the O(log r + κ) binary digits of the constant ⌊2^κ r(−ln(1 − y/r))⌋. This makes O(r) neurons.
The number has to be multiplied by 2^a and divided by 2^κ. Let w = O(log r + κ) be its number of digits, and write a = w a' + a'' with 0 ≤ a'' < w. A first shift by a'' takes O(w²) gates. The second shift is by a multiple of w, so every output digit has at most two sources, chosen by the value of a', and takes O(1) AND gates; with the lines for a' and a'' this makes O(w² + log n) gates. Then w² = O(r), and the result has O(log n) digits.
It is rounded to the nearest integer with an adder of O(log n + κ) gates and depth O(log log n + log(1/ε)), which runs beside the cycles and gives its result O(log log n + log(1/ε)) rounds after the last change of the registers, before the presentation of the item ends.

**Precision.** For F = 0 the output is 0. Let F ≥ 1, so C_0 ≥ 1 or a ≥ 1. If C_0 = y ≥ 1, the constant is at least 2^κ y, so rounding it down changes the number by a factor of at least 1 − 2^{−κ} ≥ 1 − ε/16. The case C_0 = 0 with F ≥ 1 does not occur when |F̂₀ − F| ≤ εF/4. So before the last rounding the error is at most εF/2. If εF/2 < 1/2, the rounded number is F. Otherwise the last rounding adds at most 1/2 ≤ εF/2. So |F̂ − F| ≤ εF.

**Sum.** The network has O(r + log n) = O(ε⁻² + log n) neurons. The persistence time is 2P₀ + D = O(log(1/ε) + log log n), since log g = O(log log(1/ε) + log log log n). ∎

## Scope

- The items are fixed independently of the random weights, as in [1].
- The error probability is for each fixed time.
- The constants are not optimized.

Not formalized: Theorem 1.

## Numerical check

`sim/distinct.py <seed> <seconds>` runs the registers with codes and tags for streams with up to 2^17 different items and repetitions, for r = 240, 960, 2400 and g = 24, compares the base and all counters with values computed from the full numbers m_j, and measures the error of the estimate.

`sim/gates.py <seed> <seconds>` builds the network from threshold gates that are all excitatory or inhibitory, for n = 64 and (r, g) = (4, 2), (8, 4), (12, 4), with 1,374 to 3,681 neurons. In 256 streams with 37,120 cycles, all memory bits, tags, counters and the base agreed with the registers after every cycle, and 15,271 outputs at the end of a presentation were right. Another 89 outputs were not compared: there the base had to grow twice in a row, which Lemma 2 (i) excludes for large r. The output part alone was checked for all values of C_0 and bases up to 40. These sizes test the wiring and the timing, not the error ε or the asymptotic number of neurons.

## References

1. Y. Hitron, C. Musco, M. Parter. Spiking neural networks through the lens of streaming algorithms. DISC 2020, LIPIcs 179, 10. arXiv:2010.01423.
2. D. M. Kane, J. Nelson, D. P. Woodruff. An optimal algorithm for the distinct elements problem. PODS 2010.
3. J. Błasiok. Optimal streaming and tracking distinct elements with high probability. SODA 2018.
4. D. Dubhashi, D. Ranjan. Balls and bins: a study in negative dependence. Random Structures and Algorithms 13, 1998.
