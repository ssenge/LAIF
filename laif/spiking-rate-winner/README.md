# The most active of n inputs with few auxiliary spiking neurons

23 December 2026

In a non-binary winner-take-all problem, n input neurons fire at random with different rates, and a spiking network has to select an input whose rate is within a constant factor of the highest one. In [1, Section 6.1.2] a solution with O(n log n) auxiliary neurons is stated [2], and it is said that Ω(n log n) may in fact be necessary in the basic model, since a short firing history has to be recorded for each input. The networks below need fewer auxiliary neurons. They test groups of inputs in turns with common clocks, and for each group they keep only the binary number of spikes.

Two points differ from [1]. The networks here start with all neurons off, while [1] asks for convergence from every initial state. And the n output neurons, which are not counted as auxiliary, also read the inputs during the computation, so outputs fire before a winner is selected.

| | Previous best bound | Here, all neurons off at the start | Status |
|---|---|---|---|
| Auxiliary neurons for an input with a rate within a constant factor of the highest rate r* | O(n log n) [1, 2], rounds not stated in [1] | O(A log log n + log n + log(1/r_min)) with O((n/A) · log n / r*) rounds, for every 1 ≤ A ≤ n (Theorem 1) | Proof.paper |
| Choice of input i with probability r_i / Σ r_j, a variant suggested in [1] | none stated | O(log n) auxiliary neurons and O(n / Σ r_j) expected rounds (Theorem 2) | Proof.paper |

Here r_min is a known lower bound for r*. Let r_min be at least 1/poly(n). Then A = 1 gives O(log n) auxiliary neurons with O(n log n / r*) rounds, and A = n / log n gives a sublinear number, O(n log log n / log n), with only O(log² n / r*) rounds. To our knowledge the bounds are new.

*Remark (one counter for each input).* For O(log n / r*) rounds a simple race is enough. Every input has its own binary counter up to h = Θ(log n), and the first input that reaches h wins, with the smallest index in case of a tie. By Chernoff's bound the input with rate r* reaches h within 2h/r* samples, and no input with a rate of at most r*/4 does, with high probability. This takes O(n log log n) auxiliary neurons and no r_min.

## Model

The model is that of [1]. The network works in rounds. A neuron u with bias b(u) ≥ 0 has the potential s = Σ w(v, u) − b(u) over the neurons v that fired in the round before, and it fires with probability 1/(1 + e^{−s/λ}), where λ = Θ(1/log n). Every neuron has only outgoing weights ≥ 0 or only outgoing weights ≤ 0. There are n input neurons and n output neurons, all excitatory, and the inputs have no incoming edges. All other neurons are *auxiliary*, and they are counted. All neurons except the inputs are off in round 0.

Input i fires in every round with probability r_i, independently of all other inputs and rounds [1, Section 6.1.2]. Let r* = max r_i > 0. The network has *selected* input i in round t if from round t on output i fires in every round and no other output fires.

**Gates.** We use neurons with integer weights and an integer threshold T ≥ 1, which fire if and only if the weighted sum is at least T. With doubled weights and the bias 2T − 1 the potential is an odd integer, positive if and only if the gate has to fire. So a gate is wrong with probability at most n^{−c'}, where c' grows as the constant in λ gets smaller. A *coin* is a neuron with bias 0 and no incoming edges, which fires with probability 1/2 in every round. The theorems are stated for exact gates and fair coins. In the model with the sigmoid, let r* (in Theorem 2 the sum Σ r_j) be at least 1/poly(n). Then the theorems hold up to an additional error probability of n^{−c}, and the selected output stays the only one for every polynomial number of rounds.
A neuron that would need outgoing weights of both signs is replaced by two copies with the same incoming edges. This is never done with inputs, outputs or coins.

## Theorem 1

*Let 1 ≤ A ≤ n, c > 0 and 2^{−n} ≤ r_min ≤ 1. There is a network with O(A log log n + log n + log(1/r_min)) auxiliary neurons that for all rates with r\* ≥ r_min selects an input i with r_i > r\*/4 within O((n/A) · log n / r\*) rounds, with probability at least 1 − n^{−c}.*

(n is assumed to be large enough that log log n ≥ 1. The constants depend on c.)

## Theorem 2

*Let n be a power of two. There is a network with O(log n) auxiliary neurons that selects exactly one input, and this is input i with probability exactly r_i / Σ_j r_j. The expected number of rounds is O(n / Σ_j r_j).*

## The algorithm of Theorem 1

Divide the inputs into A blocks of at most 2^ν inputs, where 2^ν is the smallest power of two that is at least n/A. The input at position p of block a is called (a, p). Let m = 2^μ be a power of two with μ ≥ 2, of order log n, and K = ⌈log₂(1/r_min)⌉.

The algorithm has *stages* k = 0, 1, ..., K, and each stage has 2^ν *windows*, one for each position p. A window of stage k consists of m 2^k samples: in each of them the inputs (a, p) of all blocks are read in the same round, and for every block a counter counts the spikes of its input. If at the end of a window some counter is at least 3m/4, the algorithm stops, and the winner is (a, p) for the first such block a. Otherwise the counters are set to 0, and the next window begins. After stage K the last stage is repeated.

**Lemma 3.** *With m ≥ 32((c + 1) ln n + ln(K + 1)) the algorithm stops with a winner of rate > r\*/4 in a stage k ≤ k₀ = ⌈log₂(1/r\*)⌉, with probability at least 1 − n^{−c}.*

*Proof.* Consider a window of stage k and an input with rate r. The number of its spikes is binomial with mean m 2^k r. If r ≥ 2^{−k}, the mean is at least m, and by Chernoff's bound the number is below 3m/4 with probability at most e^{−m/32}. If r ≤ 2^{−k−1}, the mean is at most m/2, and the number is at least 3m/4 with probability at most e^{−m/24}.
In the stages 0, ..., k₀ ≤ K there are at most (K + 1) n pairs of a stage and an input. So with probability at least 1 − (K + 1) n e^{−m/32} ≥ 1 − n^{−c} none of these errors would occur in them.
Then the input with the rate r* ≥ 2^{−k₀} passes in stage k₀ at the latest, and a winner of a stage k ≤ k₀ has a rate above 2^{−k−1} ≥ 2^{−k₀−1} > r*/4, since 2^{−k₀} > r*/2. ∎

The number of samples up to the end of stage k₀ is at most Σ_{k ≤ k₀} 2^ν m 2^k < 2^{ν+1} m 2^{k₀} < 2^{ν+2} m / r*. This is O((n/A) log n / r*), since K ≤ n gives m = O(log n).

## The network of Theorem 1

A stored bit is an auxiliary neuron with a self-loop of weight 2 and threshold 2. It is switched on by a gate with weight 2 to it, and off by a gate with weight −2. Both gates fire at fixed times under conditions, and never both at the same time.

- *Start.* A neuron `on` with weight 1 from all inputs and from itself and threshold 1. In the round after it has fired for the first time, a gate with weight 1 from `on` and weight −1 from a neuron that repeats `on` one round later fires once and starts the ring.
- *Ring.* Twelve neurons ρ_0, ..., ρ_11, which fire one after the other in a circle. One turn is a *slot*, and each slot takes one sample.
- *Registers.* The position p (ν bits), the time T inside the window (μ + K bits), the stage in unary (bits s_1, ..., s_K, where s_1, ..., s_k are on in stage k), for each block a counter of μ + 1 bits, a bit `done`, and for each block a bit F_a.
- *Outputs.* A gate S fires after ρ_0 if `done` is off. The output of input i = (a, p) has weight 1 from input i, weight 1 from S, weight 2 from F_a, weight 2 from the bits of the position register that are 1 in p, weight −2 from its other bits, and threshold 2 + 2|p|, where |p| is the number of digits 1 of p. If the register shows p, the output fires if and only if F_a is on, or S and input i have fired. Otherwise the register contributes at most 2|p| − 2. S and F_a are never on together, since F_a is switched on one round after `done`, and S fires only at the start of a slot and only while `done` is off. So the other terms add at most 3, and the output does not fire.
- *Counters.* For each block an OR gate reads its outputs. If it fires at the time of the sample and the counter is below 3m/4, the counter is increased by 1. A counter with bits b_0, b_1, ... is increased by switching b_q on if b_q is off and b_0, ..., b_{q−1} are on, and off if b_0, ..., b_q are on. This takes two gates for each bit and O(1) rounds.
- *End of a window.* The window ends if the first μ bits of T and those bits μ + l − 1 with s_l on are all 1, that is, if T = m 2^k − 1. One gate tests this: it has weight 1 from the bits of T, weight −1 from the s_l, weight 1 from `on` and threshold μ + 1. The other bits of T are 0. For each block one threshold gate tests whether the counter is 3m/4.
  At a fixed time of the slot one of three things happens, unless `done` is on. If the window has not ended, T is increased by 1. If it has ended and some counter is 3m/4, `done` is switched on, and F_a for the first such block a: for each a one gate has weight 1 from the test of block a, weight −1 from the tests of the blocks before it, and threshold 1. If it has ended and there is no such counter, T and the counters are set to 0, the position is increased by 1, and if the position was 2^ν − 1, the next bit s_l is switched on.

After `done` is on, S stays off, and the position and the F_a do not change. So exactly the output of the winner fires in every round.

*Size.* Each block has O(μ) = O(log log n) neurons, and everything else needs O(ν + μ + K) = O(log n + log(1/r_min)). Every slot has 12 rounds. The start takes O(1) rounds after the first spike of an input, and a spike occurs within O(log n / r*) rounds with probability at least 1 − n^{−c}. Together with Lemma 3 this proves Theorem 1. ∎

## Proof of Theorem 2

In every slot the network draws a uniform position i from log₂ n coins, reads input i in one round, and stops if it has fired. A slot selects input i with probability r_i / n, so given that a slot stops, the winner is i with probability r_i / Σ_j r_j. The slots are independent of each other, since each uses its own coins and one round of the inputs. The number of slots has mean n / Σ_j r_j.

The network has the start, a ring of nine neurons, the position register, `done`, S and the outputs as above, with `done` in place of F_a. An OR gate of the outputs switches `done` on. If `done` is off, each bit of the register is overwritten once in every slot by a coin, which is first repeated by a gate, so that only this gate and never the coin is split into two copies. This needs O(log n) auxiliary neurons. The start depends on the first spike of any input, but the first sample is taken in a later round, so the samples are independent of it. The start takes 1/(1 − Π_j(1 − r_j)) rounds on average, which is O(1 + 1/Σ_j r_j). ∎

## Scope

- In these networks the product of the number of blocks and the number of rounds is of the order n log n / r*. No lower bound is claimed.
- The rates do not change over time.
- The networks do not recover from arbitrary initial states.

Not formalized: Theorems 1 and 2.

## Numerical check

`sim/winner.py <seed> <seconds>` builds the networks from threshold gates, checks that no bias is negative and that every neuron has one sign, and starts with all neurons off. For Theorem 1 with (A, n) = (1, 8), (2, 8), (8, 8), (1, 32), (4, 32), (32, 32) the network chose the same winner as the algorithm on the same spikes in each of 1,572 runs, with 96, 115, 245, 105, 178 and 922 auxiliary neurons. The algorithm alone was run 116,969 times for n = 256 and m = 256, with all rates except the highest one below a quarter of it, and always chose the right input. The windows of the networks (m = 8 and 16) are shorter than Lemma 3 asks for, so these runs test the wiring and not the error probability. For Theorem 2 with n = 8 the frequencies of the winners were compared with r_i / Σ r_j by a chi-square test. The sigmoid of the model is replaced by its limit: exact gates and fair coins.

## References

1. N. Lynch, C. Musco, M. Parter. Winner-take-all computation in spiking neural networks. arXiv:1904.12591, 2019.
2. N. Lynch, C. Musco, M. Parter. Spiking neural networks: an algorithmic perspective. Workshop on Biological Distributed Algorithms (BDA), 2017.
